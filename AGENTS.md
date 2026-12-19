# DAS-MathPy Cognitive Core — Always-On Rules

- All Lean 4.36.0 modules in `lean/` MUST remain **100% zero external imports (`Mathlib`-free)** with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, verified via `lake clean && lake build` and `lake env leanchecker --fresh M19_UnifiedFullMetaAudit`.
- New core modules (`M24+`) MUST target literal zero axioms (`[]` — `does not depend on any axioms`) and register their 7D structural signature in `das_math_toolkit/structural_morphism_mapper.py` plus `agi_meta_orchestrator.py`.
- Before any commit or push, run `python -B -m unittest discover -s tests -v`, remove stray `__pycache__`, and confirm zero secrets or hardcoded local paths.
- Coordinate autonomous evolution cycles and CEV problem capture via `das-self-evolving-orchestrator` using the `das-autonomous-evolution-loop` skill.
