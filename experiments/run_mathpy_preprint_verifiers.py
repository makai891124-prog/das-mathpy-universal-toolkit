"""Parallel item-by-item execution auditor for standalone Python verification scripts inside `mathpy/preprints`.

Uses Popen + Windows process-tree termination (`taskkill /F /T /PID`) on timeout so scripts
that spawn multiprocessing workers never deadlock on inherited stdout/stderr pipes.
Scrubs local user home paths from captured stderr tails and emits a single authoritative
`root_cause_breakdown` alongside detected `git core.autocrlf` configuration.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MATHPY_DIR = Path(os.environ.get("MATHPY_DIR", str(ROOT.parent / "mathpy")))
PREPRINTS_DIR = MATHPY_DIR / "preprints"
OUT_FILE = ROOT / "results" / "mathpy_preprint_verifiers_audit.json"
OUT_FILE.parent.mkdir(parents=True, exist_ok=True)
TIMEOUT_S = 20.0
MAX_WORKERS = 8

RX_USER_PATH = re.compile(r"[A-Za-z]:\\Users\\[^\\\s]+", re.IGNORECASE)


def _scrub_paths(txt: str) -> str:
    return RX_USER_PATH.sub(r"<USER_HOME>", txt)


def is_entrypoint_script(p: Path) -> bool:
    name = p.name.lower()
    if name in {"__init__.py", "certificate_data.py", "interval_bounds.py"}:
        return False
    txt = p.read_text(encoding="utf-8", errors="ignore")
    if "if __name__" in txt:
        return True
    if any(k in name for k in ("verify", "check", "test", "reproduce", "run_")):
        return True
    return False


def _kill_tree(pid: int) -> None:
    if os.name == "nt":
        subprocess.run(
            ["taskkill", "/F", "/T", "/PID", str(pid)],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )


def classify_root_cause(status: str, script_rel: str, stdout_tail: str, stderr_tail: str) -> str:
    if status == "PASS":
        return "PASS"
    if status == "TIMEOUT_20S":
        return "TIMEOUT_20S"
    msg = (stderr_tail + " " + stdout_tail).lower()
    # Explicit high-precision checks before broad substring checks:
    if '"sources_unchanged": true' in msg or "sources_unchanged" in msg:
        return "CPP_OR_EXTERNAL_TOOLCHAIN_FAILURE"
    if "file set differs from its manifest" in msg or "curated certificate file set" in msg:
        return "MANIFEST_FILESET_MISMATCH"
    if any(w in msg for w in ("posix", "/tmp/", "'resource'", "'flint'")):
        return "POSIX_OR_OPTIONAL_C_DEP"
    # Check manifest/integrity hash mismatches BEFORE CLI usage checks (argparse.error() prints "usage:")
    if any(
        w in msg
        for w in (
            "sha256",
            "sha-256",
            "hash mismatch",
            "source integrity mismatch",
            "manifest",
            "checksum mismatch",
            "packaged parameter data changed",
            "differs from the source",
            "assert digest ==",
            "boundary-independent.py",
        )
    ) or ("boundary-independent.py" in script_rel and "assertionerror" in msg):
        return "WINDOWS_CRLF_MANIFEST_HASH_MISMATCH"
    if any(
        w in msg
        for w in (
            "the following arguments are required:",
            "required:",
            "use intermediate, exceptional",
        )
    ):
        return "REQUIRES_CLI_ARGS"
    if "filenotfounderror" in msg:
        return "MISSING_RELATIVE_DATA_FILE"
    return "OTHER_RUNTIME_ERROR"


def detect_git_autocrlf() -> bool:
    try:
        proc = subprocess.run(
            ["git", "-C", str(MATHPY_DIR), "config", "core.autocrlf"],
            capture_output=True,
            text=True,
            check=False,
        )
        return proc.stdout.strip().lower() == "true"
    except Exception:
        return False


def run_one(item: tuple[int, Path], sub_env: dict[str, str]) -> dict[str, object]:
    idx, p = item
    rel = str(p.relative_to(PREPRINTS_DIR)).replace("\\", "/")
    paper_dir = rel.split("/")[0]
    t0 = time.perf_counter()
    with tempfile.TemporaryFile(mode="w+b") as f_out, tempfile.TemporaryFile(mode="w+b") as f_err:
        try:
            proc = subprocess.Popen(
                [sys.executable, "-B", str(p)],
                cwd=str(p.parent),
                env=sub_env,
                stdin=subprocess.DEVNULL,
                stdout=f_out,
                stderr=f_err,
            )
            try:
                rc = proc.wait(timeout=TIMEOUT_S)
            except subprocess.TimeoutExpired:
                _kill_tree(proc.pid)
                try:
                    proc.wait(timeout=3.0)
                except subprocess.TimeoutExpired:
                    pass
                dt = round(time.perf_counter() - t0, 3)
                return {
                    "index": idx,
                    "paper_dir": paper_dir,
                    "script": rel,
                    "status": "TIMEOUT_20S",
                    "root_cause": "TIMEOUT_20S",
                    "returncode": None,
                    "elapsed_s": dt,
                    "stdout_tail": "",
                    "stderr_tail": f"Exceeded {int(TIMEOUT_S)}s bounded audit timeout (process tree killed)",
                }
            dt = round(time.perf_counter() - t0, 3)
            f_out.seek(0)
            f_err.seek(0)
            stdout_txt = _scrub_paths(f_out.read().decode("utf-8", errors="replace").strip())
            stderr_txt = _scrub_paths(f_err.read().decode("utf-8", errors="replace").strip())
            ok = rc == 0
            status = "PASS" if ok else "FAIL"
            rc_label = classify_root_cause(status, rel, stdout_txt[-500:], stderr_txt[-500:])
            return {
                "index": idx,
                "paper_dir": paper_dir,
                "script": rel,
                "status": status,
                "root_cause": rc_label,
                "returncode": rc,
                "elapsed_s": dt,
                "stdout_tail": stdout_txt[-300:],
                "stderr_tail": stderr_txt[-300:],
            }
        except Exception as exc:
            dt = round(time.perf_counter() - t0, 3)
            return {
                "index": idx,
                "paper_dir": paper_dir,
                "script": rel,
                "status": "ERROR",
                "root_cause": "OTHER_RUNTIME_ERROR",
                "returncode": -1,
                "elapsed_s": dt,
                "stdout_tail": "",
                "stderr_tail": _scrub_paths(str(exc))[:300],
            }


def main() -> int:
    t_start = time.perf_counter()
    all_py = sorted(PREPRINTS_DIR.rglob("*.py"))
    entrypoints = [p for p in all_py if is_entrypoint_script(p)]
    print(
        f"Found {len(all_py)} .py files in preprints/; executing {len(entrypoints)} entrypoints "
        f"({MAX_WORKERS} workers, {int(TIMEOUT_S)}s timeout each)...",
        flush=True,
    )

    sub_env = dict(os.environ)
    sub_env["PYTHONUTF8"] = "1"
    sub_env["PYTHONIOENCODING"] = "utf-8"
    sub_env["MPLBACKEND"] = "Agg"

    results: list[dict[str, object]] = []
    done = 0
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        futs = [ex.submit(run_one, (idx, p), sub_env) for idx, p in enumerate(entrypoints, start=1)]
        for fut in as_completed(futs):
            results.append(fut.result())
            done += 1
            if done % 15 == 0 or done == len(entrypoints):
                print(f"  Progress: {done}/{len(entrypoints)} ({time.perf_counter() - t_start:.1f}s)", flush=True)

    results.sort(key=lambda r: int(r["index"]))
    passed = sum(1 for r in results if r["status"] == "PASS")
    failed = sum(1 for r in results if r["status"] in ("FAIL", "ERROR"))
    timed_out = sum(1 for r in results if r["status"] == "TIMEOUT_20S")

    root_cause_breakdown: dict[str, int] = {}
    for r in results:
        if r["status"] != "PASS":
            k = str(r["root_cause"])
            root_cause_breakdown[k] = root_cause_breakdown.get(k, 0) + 1

    summary = {
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_total_s": round(time.perf_counter() - t_start, 2),
        "timeout_per_script_s": TIMEOUT_S,
        "git_core_autocrlf_detected": detect_git_autocrlf(),
        "total_py_files": len(all_py),
        "executed_entrypoints": len(entrypoints),
        "passed": passed,
        "failed": failed,
        "timed_out": timed_out,
        "root_cause_breakdown": root_cause_breakdown,
        "results": results,
    }
    OUT_FILE.write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")
    print(
        f"Preprint verifier audit complete in {summary['elapsed_total_s']}s: "
        f"PASS={passed}, FAIL={failed}, TIMEOUT={timed_out} / {len(entrypoints)} | "
        f"root_cause_breakdown={root_cause_breakdown}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
