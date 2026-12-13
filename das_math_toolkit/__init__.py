"""DAS-MathPy Universal Mathematical Structure Toolkit v0.2.0.

Full-spectrum 17-discipline + Higher-Abstraction Meta-Unification toolkit:
- 19 zero-import Lean 4.36.0 files (`M01`–`M19`, 78 unconditionally verified headline theorems);
- 17 executable Python/CUDA engines (`M01`–`M07`, `M09`–`M18`) + unified CLI meta-orchestrator.
"""

from .agi_meta_orchestrator import run_all_toolkit_verifications

__version__ = "0.2.0"
__all__ = ["run_all_toolkit_verifications", "__version__"]
