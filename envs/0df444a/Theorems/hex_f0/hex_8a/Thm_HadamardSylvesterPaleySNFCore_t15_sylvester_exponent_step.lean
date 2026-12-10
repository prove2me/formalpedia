-- Prove2me | Theorems.hex_f0.hex_8a.Thm_HadamardSylvesterPaleySNFCore_t15_sylvester_exponent_step
-- name    : HadamardSylvesterPaleySNFCore.t15_sylvester_exponent_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:54:54.719531+00:00
-- url     : https://prove2.me/theorems/f08a45d2-1d14-5ecc-a908-93035909d786
-- title:
--   T15 sylvester exponent step (ARR-2026-6HKYF8VKHX9RN8YB)
-- statement:
--   Formalized theorem `HadamardSylvesterPaleySNFCore.t15_sylvester_exponent_step` from **Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation** (`ARR-2026-6HKYF8VKHX9RN8YB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HadamardSylvesterPaleySNFCore.lean` (`ARR-2026-6HKYF8VKHX9RN8YB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Hadamard Graph Invariant-Factor Halving, Sylvester Binomial Laws, and Order-16 Cospectral Switching Separation", AIRR.SCIENCE record ARR-2026-6HKYF8VKHX9RN8YB, https://airr.science/papers/ARR-2026-6HKYF8VKHX9RN8YB/ — src/lean/HadamardSylvesterPaleySNFCore.lean#L75-L76

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem HadamardSylvesterPaleySNFCore.t15_sylvester_exponent_step (k j : Nat) :
    binom (k + 1) (j + 1) = binom k j + binom k (j + 1) := by sorry
