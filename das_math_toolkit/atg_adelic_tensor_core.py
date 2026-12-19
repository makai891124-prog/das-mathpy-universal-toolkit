"""M25: Arithmetic Tensor Geometry Core (ATG-Core) Executable Verification Engine.

Operationalizes `M25_ATG_AdelicTensorCore.lean` (literal zero-axiom `[]` Lean 4.36.0 core)
and bridges `M01` (`tensor_rank`), `M07` (`logic_memory_barriers`), `M21`
(`grobner_free_normal_form`), and `M22` (`explicit_arith_descent`):

1. Exact multi-site projective `0 <-> inf` Mobius duality & Ostrowski adelic valuation
   balance verifier (`|q|_inf * prod_p |q|_p = 1`, exact valuation additivity & duality);
2. Characteristic-`p` Frobenius normal-form projector (wrapping/extending `M21`:
   `modByMonic` idempotence, Freshman's Dream `(a + b)^(p^e) = a^(p^e) + b^(p^e)`,
   exact char-2 square-norm odd-degree cancellation & even-degree projection, and
   F-purity / nilpotent obstruction rank diagnostics);
3. Fraction-free Bareiss integer norm & companion-matrix invariant checker (wrapping/extending
   `M22`: exact `2x2` & `n x n` Bareiss multiplicativity, exact `3x3` one-step Bareiss
   pivot-divisibility check, ring homomorphism `M_alpha @ M_beta = M_{alpha*beta mod f}`,
   Cayley-Hamilton annihilation, and unimodular similarity invariance);
4. Multi-site Kronecker tensor-rank bounder (`M01` bridge: exact `R(B1 (x) B2) <= r1 * r2`
   composition verified on integer `Complex(3) (x) Mat2(7)` rank-21 scheme plus `M01`
   Karatsuba, Howell-Lafon, and Strassen cross-checks).

Zero secrets, 100% deterministic, emits canonical SHA-256 receipts via `run_benchmark()`.
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import asdict, dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

from .explicit_arith_descent import (
    companion_field_norm,
    companion_matrix_monic,
    eval_poly_on_matrix_int,
    exact_int_det_bareiss,
)
from .grobner_free_normal_form import (
    frobenius_matrix_mod_monic,
    gf_p_rank,
    poly_add_mod_p,
    poly_mod_by_monic,
    poly_mul_mod_p,
    poly_pow_mod_monic,
    verify_freshmans_dream_normal_form,
)
from .logic_memory_barriers import verify_adelic_product_formula
from .tensor_rank import howell_lafon_quat_mul, karatsuba_complex_mul, strassen_matmul


# ---------------------------------------------------------------------------
# 1. Projective 0 <-> inf Duality & Multi-Site Adelic Valuation Conservation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AdelicSite:
    """Single prime-site factor entry `(prime, num_exp, den_exp)` matching `M25.AdelicSite`."""

    prime: int
    num_exp: int
    den_exp: int

    @property
    def valuation(self) -> int:
        return self.num_exp - self.den_exp

    def dual_0_inf(self) -> "AdelicSite":
        """Exact projective `0 <-> inf` Mobius involution `q |-> 1/q`."""
        return AdelicSite(prime=self.prime, num_exp=self.den_exp, den_exp=self.num_exp)

    def mul_same_site(self, other: "AdelicSite") -> "AdelicSite":
        if self.prime != other.prime:
            raise ValueError(f"Cannot combine distinct prime sites {self.prime} and {other.prime}")
        return AdelicSite(
            prime=self.prime,
            num_exp=self.num_exp + other.num_exp,
            den_exp=self.den_exp + other.den_exp,
        )


def _prime_factorize_int(n: int) -> Dict[int, int]:
    m = abs(int(n))
    if m == 0:
        raise ValueError("Cannot prime-factorize 0 for adelic valuation")
    fac: Dict[int, int] = {}
    p = 2
    while p * p <= m:
        while m % p == 0:
            fac[p] = fac.get(p, 0) + 1
            m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


def factorize_rational_to_sites(num: int, den: int = 1) -> List[AdelicSite]:
    """Factor a nonzero rational `num / den` into an exact list of `AdelicSite` entries."""
    if num == 0 or den == 0:
        raise ValueError("Adelic factorization requires nonzero num and den")
    q = Fraction(int(num), int(den))
    fn = _prime_factorize_int(abs(q.numerator))
    fd = _prime_factorize_int(abs(q.denominator))
    primes = sorted(set(fn.keys()) | set(fd.keys()))
    return [AdelicSite(prime=p, num_exp=fn.get(p, 0), den_exp=fd.get(p, 0)) for p in primes]


def _adelic_cleared_balance(sites: Sequence[AdelicSite]) -> Dict[str, Any]:
    prod_num = 1
    prod_den = 1
    fin_num = 1
    fin_den = 1
    for s in sites:
        prod_num *= s.prime ** s.num_exp
        prod_den *= s.prime ** s.den_exp
        fin_num *= s.prime ** max(s.den_exp - s.num_exp, 0)
        fin_den *= s.prime ** max(s.num_exp - s.den_exp, 0)
    return {
        "prod_num": prod_num,
        "prod_den": prod_den,
        "finite_place_num": fin_num,
        "finite_place_den": fin_den,
        "exact_balance": (prod_num * fin_num == prod_den * fin_den),
    }


def verify_multisite_adelic_balance(rationals: Sequence[Tuple[int, int]]) -> Dict[str, Any]:
    """Certify multi-site Ostrowski balance, product conservation, and `0 <-> inf` involution.

    Matches `M25.dual0Inf_involution` and `M25.adelic_product_balance_preserved`, and
    cross-checks against `M07.verify_adelic_product_formula`.
    """
    if not rationals:
        raise ValueError("Provide at least one nonzero rational pair (num, den)")

    per_site_reports: List[Dict[str, Any]] = []
    concatenated_sites: List[AdelicSite] = []
    combined_valuations: Dict[int, int] = {}
    running_prod = Fraction(1, 1)

    for num, den in rationals:
        sites = factorize_rational_to_sites(num, den)
        dual_sites = [s.dual_0_inf() for s in sites]
        double_dual_sites = [s.dual_0_inf() for s in dual_sites]
        bal = _adelic_cleared_balance(sites)
        dual_bal = _adelic_cleared_balance(dual_sites)
        m07_check = verify_adelic_product_formula(num, den)

        involution_ok = (
            double_dual_sites == sites
            and dual_bal["prod_num"] == bal["prod_den"]
            and dual_bal["prod_den"] == bal["prod_num"]
            and all(ds.valuation == -s.valuation for s, ds in zip(sites, dual_sites))
        )
        per_site_reports.append(
            {
                "rational": m07_check["rational"],
                "site_count": len(sites),
                "exact_balance": bal["exact_balance"],
                "dual_0_inf_balance": dual_bal["exact_balance"],
                "dual_0_inf_involution_ok": involution_ok,
                "m07_cross_check_passed": m07_check["passed"],
            }
        )
        concatenated_sites.extend(sites)
        for s in sites:
            combined_valuations[s.prime] = combined_valuations.get(s.prime, 0) + s.valuation
        running_prod *= Fraction(int(num), int(den))

    concat_bal = _adelic_cleared_balance(concatenated_sites)
    product_m07 = verify_adelic_product_formula(running_prod.numerator, running_prod.denominator)
    expected_vp = {str(p): v for p, v in sorted(combined_valuations.items()) if v != 0}
    valuation_additivity_ok = (product_m07["finite_valuations_vp"] == expected_vp)

    passed = (
        all(
            r["exact_balance"]
            and r["dual_0_inf_balance"]
            and r["dual_0_inf_involution_ok"]
            and r["m07_cross_check_passed"]
            for r in per_site_reports
        )
        and concat_bal["exact_balance"]
        and product_m07["passed"]
        and valuation_additivity_ok
    )
    return {
        "rational_count": len(rationals),
        "per_rational": per_site_reports,
        "tensor_product_rational": f"{running_prod.numerator}/{running_prod.denominator}",
        "concatenated_site_count": len(concatenated_sites),
        "concatenated_exact_balance": concat_bal["exact_balance"],
        "valuation_additivity_exact": valuation_additivity_ok,
        "combined_valuations_vp": expected_vp,
        "passed": bool(passed),
    }


# ---------------------------------------------------------------------------
# 2. Characteristic-p Frobenius Normal-Form Projector (Wrapping/Extending M21)
# ---------------------------------------------------------------------------


def verify_char2_polynomial_square_projection(poly_coeffs: Sequence[int]) -> Dict[str, Any]:
    """Certify `M25.atg_char2_square_norm_cancel` on arbitrary degree `P in F_2[x]`:
    all odd-degree coefficients of `P^2` vanish and `(P^2)_{2m} = P_m (mod 2)`.
    """
    p_bits = [int(c) % 2 for c in poly_coeffs]
    p_sq = poly_mul_mod_p(p_bits, p_bits, p=2)
    max_len = max(len(p_sq), 2 * len(p_bits))
    odd_all_zero = all((p_sq[k] if k < len(p_sq) else 0) == 0 for k in range(1, max_len, 2))
    even_matches_frob = all(
        (p_sq[2 * m] if 2 * m < len(p_sq) else 0) == p_bits[m] for m in range(len(p_bits))
    )
    return {
        "input_poly_f2": p_bits,
        "square_poly_f2": p_sq,
        "odd_degrees_vanish": odd_all_zero,
        "even_degrees_project_exact": even_matches_frob,
        "passed": bool(odd_all_zero and even_matches_frob),
    }


def project_frobenius_normal_form(
    poly_a: Sequence[int],
    poly_b: Sequence[int],
    monic_mod: Sequence[int],
    p: int,
    e: int = 1,
) -> Dict[str, Any]:
    """Groebner-free Frobenius normal-form projector over `F_p[x]/(monic_mod)` (extends `M21`)."""
    a_nf = poly_mod_by_monic(poly_a, monic_mod, p)
    b_nf = poly_mod_by_monic(poly_b, monic_mod, p)
    idempotent_ok = (
        poly_mod_by_monic(a_nf, monic_mod, p) == a_nf
        and poly_mod_by_monic(b_nf, monic_mod, p) == b_nf
    )

    q = p**e
    sum_nf = poly_add_mod_p(a_nf, b_nf, p)
    lhs = poly_pow_mod_monic(sum_nf, q, monic_mod, p)
    rhs = poly_add_mod_p(
        poly_pow_mod_monic(a_nf, q, monic_mod, p),
        poly_pow_mod_monic(b_nf, q, monic_mod, p),
        p,
    )
    frobenius_linear_ok = (lhs == rhs) and verify_freshmans_dream_normal_form(a_nf, b_nf, monic_mod, p)

    frob_mat = frobenius_matrix_mod_monic(monic_mod, p=p, e=e)
    rank = gf_p_rank(frob_mat, p=p)
    deg = len(monic_mod) - 1
    is_f_pure_separable = (rank == deg)

    char2_cancel: Optional[Dict[str, Any]] = None
    if p == 2:
        char2_cancel = verify_char2_polynomial_square_projection(a_nf)

    passed = idempotent_ok and frobenius_linear_ok and (char2_cancel is None or char2_cancel["passed"])
    return {
        "characteristic_p": p,
        "frobenius_power_e": e,
        "degree": deg,
        "a_normal_form": a_nf,
        "b_normal_form": b_nf,
        "mod_by_monic_idempotent": idempotent_ok,
        "frobenius_additive_exact": frobenius_linear_ok,
        "frobenius_matrix": frob_mat,
        "frobenius_rank": rank,
        "f_pure_separable": is_f_pure_separable,
        "char2_square_norm_cancel": char2_cancel,
        "passed": bool(passed),
    }


# ---------------------------------------------------------------------------
# 3. Fraction-Free Bareiss Norm & Companion-Matrix Invariant Checker (Extends M22)
# ---------------------------------------------------------------------------


def _mat_mul_int(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> List[List[int]]:
    n = len(A)
    return [[sum(int(A[i][k]) * int(B[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]


def _poly_mul_mod_monic_int(
    a: Sequence[int], b: Sequence[int], monic_mod: Sequence[int]
) -> List[int]:
    """Exact polynomial product mod a monic integer polynomial over `Z[x]/(f(x))`."""
    d = len(monic_mod) - 1
    if d <= 0 or int(monic_mod[-1]) != 1:
        raise ValueError("Modulus must be a non-constant monic integer polynomial")
    prod = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            prod[i + j] += int(ca) * int(cb)
    while len(prod) - 1 >= d:
        lead = prod[-1]
        shift = (len(prod) - 1) - d
        if lead != 0:
            for k in range(d + 1):
                prod[shift + k] -= lead * int(monic_mod[k])
        prod.pop()
    while len(prod) < d:
        prod.append(0)
    return prod


def verify_bareiss_3x3_pivot_identity(mat3: Sequence[Sequence[int]]) -> Dict[str, Any]:
    """Certify `M25.bareiss_det2_mul_exact` 3x3 fraction-free pivot divisibility:
    `(a11*a22 - a12*a21)*(a11*a33 - a13*a31) - (a11*a23 - a13*a21)*(a11*a32 - a12*a31) == a11 * det(M)`.
    """
    if len(mat3) != 3 or any(len(r) != 3 for r in mat3):
        raise ValueError("Expected a 3x3 integer matrix")
    (a11, a12, a13), (a21, a22, a23), (a31, a32, a33) = [[int(v) for v in r] for r in mat3]
    det_bareiss = exact_int_det_bareiss(mat3)
    det_cofactor = (
        a11 * (a22 * a33 - a23 * a32)
        - a12 * (a21 * a33 - a23 * a31)
        + a13 * (a21 * a32 - a22 * a31)
    )
    pivot_minor_det = (a11 * a22 - a12 * a21) * (a11 * a33 - a13 * a31) - (
        a11 * a23 - a13 * a21
    ) * (a11 * a32 - a12 * a31)
    exact_div = (pivot_minor_det == a11 * det_cofactor) and (det_bareiss == det_cofactor)
    return {
        "det_bareiss": det_bareiss,
        "det_cofactor": det_cofactor,
        "bareiss_pivot_minor_det": pivot_minor_det,
        "pivot_a11": a11,
        "exact_divisibility_zero_remainder": exact_div,
        "passed": bool(exact_div),
    }


def verify_bareiss_companion_invariants(
    monic_minpoly: Sequence[int],
    alpha_coeffs: Sequence[int],
    beta_coeffs: Sequence[int],
    unimodular_pair: Optional[Tuple[Sequence[Sequence[int]], Sequence[Sequence[int]]]] = None,
) -> Dict[str, Any]:
    """Certify exact companion-matrix ring homomorphism, Bareiss norm multiplicativity,
    Cayley-Hamilton annihilation, and unimodular similarity invariance (matches `M25` & `M22`).
    """
    d = len(monic_minpoly) - 1
    C = companion_matrix_monic(monic_minpoly)
    M_a = eval_poly_on_matrix_int(alpha_coeffs, C)
    M_b = eval_poly_on_matrix_int(beta_coeffs, C)
    M_ab_mat = _mat_mul_int(M_a, M_b)

    ab_poly = _poly_mul_mod_monic_int(alpha_coeffs, beta_coeffs, monic_minpoly)
    M_ab_poly = eval_poly_on_matrix_int(ab_poly, C)
    homomorphism_ok = (M_ab_mat == M_ab_poly)

    norm_a = exact_int_det_bareiss(M_a)
    norm_b = exact_int_det_bareiss(M_b)
    norm_ab = exact_int_det_bareiss(M_ab_mat)
    norm_mult_ok = (
        norm_ab == norm_a * norm_b
        and norm_a == companion_field_norm(alpha_coeffs, monic_minpoly)
        and norm_b == companion_field_norm(beta_coeffs, monic_minpoly)
    )

    ch_mat = eval_poly_on_matrix_int(monic_minpoly, C)
    cayley_hamilton_ok = all(v == 0 for row in ch_mat for v in row)

    # Default unimodular basis-change pair (P, Q) with P @ Q == I_d
    if unimodular_pair is None:
        P = [[1 if i == j else (1 if j == i + 1 else 0) for j in range(d)] for i in range(d)]
        Q = [[1 if i == j else ((-1) ** (j - i) if j > i else 0) for j in range(d)] for i in range(d)]
    else:
        P = [[int(v) for v in row] for row in unimodular_pair[0]]
        Q = [[int(v) for v in row] for row in unimodular_pair[1]]

    PQ = _mat_mul_int(P, Q)
    identity = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    pq_is_id = (PQ == identity)
    M_a_conj = _mat_mul_int(_mat_mul_int(P, M_a), Q)
    similarity_norm_ok = pq_is_id and (exact_int_det_bareiss(M_a_conj) == norm_a)

    passed = homomorphism_ok and norm_mult_ok and cayley_hamilton_ok and similarity_norm_ok
    return {
        "degree": d,
        "minpoly": [int(c) for c in monic_minpoly],
        "alpha_beta_mod_minpoly": ab_poly,
        "norm_alpha": norm_a,
        "norm_beta": norm_b,
        "norm_alpha_beta": norm_ab,
        "companion_homomorphism_exact": homomorphism_ok,
        "bareiss_norm_multiplicative": norm_mult_ok,
        "cayley_hamilton_exact": cayley_hamilton_ok,
        "unimodular_similarity_invariant": similarity_norm_ok,
        "passed": bool(passed),
    }


# ---------------------------------------------------------------------------
# 4. Multi-Site Kronecker Tensor-Rank Bounder (M01 Bridge)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SiteBilinearSpec:
    """Local bilinear tensor scheme specification for multi-site Kronecker composition."""

    name: str
    input_dim_a: int
    input_dim_b: int
    output_dim: int
    naive_rank: int
    certified_rank: int
    matrix_side: Optional[int] = None


def _exact_complex_mat2_kronecker_21mul(
    A_re: Sequence[Sequence[int]],
    A_im: Sequence[Sequence[int]],
    B_re: Sequence[Sequence[int]],
    B_im: Sequence[Sequence[int]],
) -> Tuple[List[List[int]], List[List[int]], int]:
    """Exact Kronecker composition `Karatsuba(3) (x) Strassen(7)` over `Z[i]^(2x2)`.

    Computes `(A_re + i A_im) @ (B_re + i B_im)` using ONLY `3 * 7 = 21` integer scalar
    multiplications (vs `4 * 8 = 32` naive), directly instantiating `M25.adelic_tensor_rank_submultiplicative`.
    """

    def strassen2_int(X: Sequence[Sequence[int]], Y: Sequence[Sequence[int]]) -> Tuple[List[List[int]], int]:
        x11, x12 = X[0][0], X[0][1]
        x21, x22 = X[1][0], X[1][1]
        y11, y12 = Y[0][0], Y[0][1]
        y21, y22 = Y[1][0], Y[1][1]
        p1 = (x11 + x22) * (y11 + y22)
        p2 = (x21 + x22) * y11
        p3 = x11 * (y12 - y22)
        p4 = x22 * (y21 - y11)
        p5 = (x11 + x12) * y22
        p6 = (x21 - x11) * (y11 + y12)
        p7 = (x12 - x22) * (y21 + y22)
        return [[p1 + p4 - p5 + p7, p3 + p5], [p2 + p4, p1 - p2 + p3 + p6]], 7

    def add2(X: Sequence[Sequence[int]], Y: Sequence[Sequence[int]]) -> List[List[int]]:
        return [[X[i][j] + Y[i][j] for j in range(2)] for i in range(2)]

    def sub2(X: Sequence[Sequence[int]], Y: Sequence[Sequence[int]]) -> List[List[int]]:
        return [[X[i][j] - Y[i][j] for j in range(2)] for i in range(2)]

    M1, c1 = strassen2_int(A_re, B_re)
    M2, c2 = strassen2_int(A_im, B_im)
    M3, c3 = strassen2_int(add2(A_re, A_im), add2(B_re, B_im))
    C_re = sub2(M1, M2)
    C_im = sub2(sub2(M3, M1), M2)
    return C_re, C_im, c1 + c2 + c3


def bound_multisite_kronecker_tensor_rank(sites: Sequence[SiteBilinearSpec]) -> Dict[str, Any]:
    """Compute exact submultiplicative Kronecker tensor-rank upper bound across multiple sites."""
    if not sites:
        raise ValueError("Provide at least one site bilinear specification")
    total_certified = 1
    total_naive = 1
    total_side = 1
    all_square_mat = True

    for s in sites:
        if s.certified_rank <= 0 or s.naive_rank <= 0:
            raise ValueError(f"Ranks must be positive for site {s.name}")
        if s.certified_rank > s.naive_rank:
            raise ValueError(f"Certified rank exceeds naive rank for site {s.name}")
        total_certified *= s.certified_rank
        total_naive *= s.naive_rank
        if s.matrix_side is not None and s.matrix_side > 1:
            total_side *= s.matrix_side
        else:
            all_square_mat = False

    savings_pct = round(100.0 * (1.0 - total_certified / total_naive), 4)
    effective_omega = (
        round(math.log(total_certified) / math.log(total_side), 6)
        if all_square_mat and total_side > 1
        else None
    )

    # Exact integer verification of Karatsuba(3) (x) Strassen(7) = 21 muls vs 32 naive
    A_re = [[3, -2], [5, 7]]
    A_im = [[-4, 1], [2, -6]]
    B_re = [[2, 9], [-3, 4]]
    B_im = [[5, -1], [8, 3]]
    C_re_21, C_im_21, muls_21 = _exact_complex_mat2_kronecker_21mul(A_re, A_im, B_re, B_im)

    # Reference naive complex 2x2 multiplication
    ref_re = [
        [
            sum(A_re[i][k] * B_re[k][j] - A_im[i][k] * B_im[k][j] for k in range(2))
            for j in range(2)
        ]
        for i in range(2)
    ]
    ref_im = [
        [
            sum(A_re[i][k] * B_im[k][j] + A_im[i][k] * B_re[k][j] for k in range(2))
            for j in range(2)
        ]
        for i in range(2)
    ]
    kron_21_exact = (C_re_21 == ref_re and C_im_21 == ref_im and muls_21 == 21)

    # M01 bridge checks: Karatsuba complex, Howell-Lafon quaternion, and Strassen 8x8
    kc_ok = karatsuba_complex_mul((3.0, -4.0), (5.0, 2.0)) == (23.0, -14.0)
    qa = np.array([1.0, 2.0, -3.0, 4.0])
    qb = np.array([-2.0, 1.0, 5.0, -1.0])
    q8 = howell_lafon_quat_mul(qa, qb)
    q_ref = np.array(
        [
            qa[0] * qb[0] - qa[1] * qb[1] - qa[2] * qb[2] - qa[3] * qb[3],
            qa[0] * qb[1] + qa[1] * qb[0] + qa[2] * qb[3] - qa[3] * qb[2],
            qa[0] * qb[2] - qa[1] * qb[3] + qa[2] * qb[0] + qa[3] * qb[1],
            qa[0] * qb[3] + qa[1] * qb[2] - qa[2] * qb[1] + qa[3] * qb[0],
        ]
    )
    quat_ok = float(np.max(np.abs(q8 - q_ref))) < 1e-12
    M1 = np.arange(1, 65, dtype=np.int64).reshape(8, 8)
    M2 = (np.arange(64, 0, -1, dtype=np.int64).reshape(8, 8)) - 30
    C_str, str_muls = strassen_matmul(M1, M2, leaf_size=1)
    strassen8_ok = bool(np.array_equal(C_str, M1 @ M2) and str_muls == 7**3)

    passed = (
        total_certified <= total_naive
        and kron_21_exact
        and kc_ok
        and quat_ok
        and strassen8_ok
    )
    return {
        "sites": [asdict(s) for s in sites],
        "kronecker_certified_rank_bound": total_certified,
        "kronecker_naive_rank": total_naive,
        "multiplication_reduction_pct": savings_pct,
        "effective_square_omega": effective_omega,
        "complex_mat2_kronecker_21mul_exact": kron_21_exact,
        "m01_bridge_karatsuba_ok": kc_ok,
        "m01_bridge_howell_lafon_ok": quat_ok,
        "m01_bridge_strassen8_exact": strassen8_ok,
        "passed": bool(passed),
    }


# ---------------------------------------------------------------------------
# 5. Unified Deterministic Benchmark & SHA-256 Receipt
# ---------------------------------------------------------------------------


def run_benchmark() -> Dict[str, Any]:
    """Run all ATG-Core verification suites and emit a deterministic SHA-256 receipt."""
    adelic_res = verify_multisite_adelic_balance(
        [(2**3 * 3 * 5**2, 7 * 11**2), (7**2 * 11, 2 * 3**2 * 13), (13 * 17, 5)]
    )

    frob_f8 = project_frobenius_normal_form(
        poly_a=[1, 0, 1, 1, 1, 0, 1],
        poly_b=[1, 1, 0, 1, 0, 1],
        monic_mod=[1, 1, 0, 1],  # x^3 + x + 1 over F_2 (separable -> F_8)
        p=2,
        e=1,
    )
    frob_nilp = project_frobenius_normal_form(
        poly_a=[1, 1, 1],
        poly_b=[0, 1, 1],
        monic_mod=[0, 0, 1],  # x^2 over F_2 (ramified/non-F-pure -> rank 1 < 2)
        p=2,
        e=1,
    )
    frob_f27 = project_frobenius_normal_form(
        poly_a=[2, 1, 2, 1, 1],
        poly_b=[1, 2, 0, 2],
        monic_mod=[1, 2, 0, 1],  # x^3 + 2x + 1 over F_3 -> F_27
        p=3,
        e=1,
    )
    frob_suite_ok = (
        frob_f8["passed"]
        and frob_f8["f_pure_separable"]
        and frob_nilp["passed"]
        and (not frob_nilp["f_pure_separable"])
        and frob_nilp["frobenius_rank"] == 1
        and frob_f27["passed"]
        and frob_f27["f_pure_separable"]
    )

    bareiss3 = verify_bareiss_3x3_pivot_identity([[5, -2, 3], [4, 7, -1], [-6, 2, 9]])
    comp_quad = verify_bareiss_companion_invariants(
        monic_minpoly=[3, -2, 1],  # x^2 - 2x + 3
        alpha_coeffs=[4, -3],
        beta_coeffs=[-2, 5],
    )
    comp_quart = verify_bareiss_companion_invariants(
        monic_minpoly=[2, 0, -2, 0, 1],  # x^4 - 2x^2 + 2 (M22 quartic benchmark)
        alpha_coeffs=[1, 1, 0, 0],
        beta_coeffs=[2, -1, 1, 0],
    )
    bareiss_suite_ok = bareiss3["passed"] and comp_quad["passed"] and comp_quart["passed"]

    kronecker_res = bound_multisite_kronecker_tensor_rank(
        [
            SiteBilinearSpec("Karatsuba_C", 2, 2, 2, naive_rank=4, certified_rank=3),
            SiteBilinearSpec("Strassen_2x2", 4, 4, 4, naive_rank=8, certified_rank=7, matrix_side=2),
            SiteBilinearSpec("HowellLafon_H", 4, 4, 4, naive_rank=16, certified_rank=8),
        ]
    )

    passed = bool(
        adelic_res["passed"]
        and frob_suite_ok
        and bareiss_suite_ok
        and kronecker_res["passed"]
    )
    core_payload = {
        "module": "M25_ATG_AdelicTensorCore",
        "adelic_multisite_balance": adelic_res,
        "frobenius_normal_form_suite": {
            "char2_f8": frob_f8,
            "char2_nilpotent_obstruction": frob_nilp,
            "char3_f27": frob_f27,
            "passed": frob_suite_ok,
        },
        "bareiss_companion_suite": {
            "bareiss_3x3_pivot_identity": bareiss3,
            "quadratic_companion_invariants": comp_quad,
            "quartic_companion_invariants": comp_quart,
            "passed": bareiss_suite_ok,
        },
        "kronecker_tensor_rank_bounder": kronecker_res,
        "passed": passed,
    }
    receipt = hashlib.sha256(
        json.dumps(core_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {**core_payload, "sha256": receipt}


def benchmark_atg_adelic_tensor_core() -> Dict[str, Any]:
    """Alias matching the `benchmark_*` naming convention in `agi_meta_orchestrator.py`."""
    return run_benchmark()


if __name__ == "__main__":
    result = run_benchmark()
    print(json.dumps(result, indent=2, sort_keys=True))
    raise SystemExit(0 if result["passed"] else 1)
