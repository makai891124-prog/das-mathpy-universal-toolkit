"""DAS-MathPy Universal Mathematical Structure Toolkit v0.10.0 (Cognitive Core).

Full-spectrum 17-discipline + Meta-Unification + Formal Engineering + Phase 8-14 Cognitive-Core Engines:
- 28 zero-import Lean 4.36.0 files (`M01`–`M19`, `M24`–`M32`: 189 unconditionally verified headline theorems,
  including 111 literal zero-axiom `[]` theorems in `M24`–`M32`, 122 literal `[]` overall);
- 31 executable Python/CUDA engines (`M01`–`M07`, `M09`–`M18`, `M20`–`M32` + `StructuralMorphismMapper` cognitive-core router).
"""

from .agi_meta_orchestrator import run_all_toolkit_verifications
from .structural_morphism_mapper import (
    STRUCTURAL_AXES,
    detect_cross_domain_transfers,
    extract_structural_signature,
    map_problem_to_core_modules,
    synthesize_expansion_blueprint,
)

__version__ = "0.10.0"
__all__ = [
    "STRUCTURAL_AXES",
    "detect_cross_domain_transfers",
    "extract_structural_signature",
    "map_problem_to_core_modules",
    "run_all_toolkit_verifications",
    "synthesize_expansion_blueprint",
    "__version__",
]
