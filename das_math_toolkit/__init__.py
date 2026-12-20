"""DAS-MathPy Universal Mathematical Structure Toolkit v0.6.0 (Cognitive Core).

Full-spectrum 17-discipline + Meta-Unification + Formal Engineering + Phase 8-10 Cognitive-Core Engines:
- 24 zero-import Lean 4.36.0 files (`M01`–`M19`, `M24`–`M28`: 121 unconditionally verified headline theorems,
  including 43 literal zero-axiom `[]` theorems in `M24`–`M28`, 54 literal `[]` overall);
- 27 executable Python/CUDA engines (`M01`–`M07`, `M09`–`M18`, `M20`–`M28` + `StructuralMorphismMapper` cognitive-core router).
"""

from .agi_meta_orchestrator import run_all_toolkit_verifications
from .structural_morphism_mapper import (
    STRUCTURAL_AXES,
    detect_cross_domain_transfers,
    extract_structural_signature,
    map_problem_to_core_modules,
    synthesize_expansion_blueprint,
)

__version__ = "0.6.0"
__all__ = [
    "STRUCTURAL_AXES",
    "detect_cross_domain_transfers",
    "extract_structural_signature",
    "map_problem_to_core_modules",
    "run_all_toolkit_verifications",
    "synthesize_expansion_blueprint",
    "__version__",
]
