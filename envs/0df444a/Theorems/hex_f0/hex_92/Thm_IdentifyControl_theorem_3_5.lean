-- Prove2me | Theorems.hex_f0.hex_92.Thm_IdentifyControl_theorem_3_5
-- name    : IdentifyControl.theorem_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:15.462955+00:00
-- url     : https://prove2.me/theorems/f0929275-4f5d-5d88-a94c-ef991f217534
-- title:
--   Theorem 3.5 — for $X\subseteq\{0,1\}^E$ every identifying set controls all cost functions
-- statement:
--   Let $E$ be a finite ground set and $X\subseteq\{0,1\}^E$ non-empty. If $S\subseteq E$ is identifying for $X$, then $S$ is controlling for $(X,\mathcal C)$ with $\mathcal C$ the class of all cost functions.
--
--   Differences from the source:
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 3.5, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 3.5** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 3.5, p. 8 (PDF 9)). Let `E` be
a finite ground set and `X ⊆ {0, 1}^E`. If `S` is identifying, it is also controlling for the
class of all cost functions.

**Formalization Note** `X` is non-empty (standing assumption, §2, p. 5 (PDF 6)); the class of all
cost functions is `Set.univ`. -/
theorem theorem_3_5 {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty)
    (hX : IsBinary X) (S : Finset E) (hS : IsIdentifying X S) :
    IsControlling X Set.univ S := by sorry

end IdentifyControl
