-- Prove2me | Theorems.hex_dd.hex_3c.Thm_Bishop_HasModulusOn_continuousOn
-- name    : Bishop.HasModulusOn.continuousOn
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T14:16:43.43692+00:00
-- url     : https://prove2.me/theorems/dd3ca7ce-e7ac-4687-9c76-3c96f43276b5
-- title:
--   A function with a modulus of uniform continuity is (classically) continuous.
-- statement:
--   A function with a modulus of uniform continuity is (classically) continuous.
--
--   ```lean
--   theorem Bishop.HasModulusOn.continuousOn{f : ℝ → ℝ} {s : Set ℝ} {ω : ℝ → ℝ}
--       (hω : HasModulusOn f s ω) : ContinuousOn f s := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Logic/ConstructiveAnalysis/ConstructiveIVT.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Logic/ConstructiveAnalysis/ConstructiveIVT.lean#L37

-- Thm stub generated from Logic/ConstructiveAnalysis/ConstructiveIVT.lean
import Mathlib
import Definitions.hex_8d.hex_ad.Def_Logic_ConstructiveAnalysis_BishopReals
import Definitions.hex_ab.hex_94.Def_Logic_ConstructiveAnalysis_ConstructiveIVT
/-
# The constructive intermediate value theorem, with explicit modulus

In Bishop's constructive analysis the classical intermediate value theorem is not
available: from `f a ≤ 0 ≤ f b` one cannot compute a point where `f` vanishes
(see `Logic/ConstructiveAnalysis/BrouwerianCounterexamples.lean`).  What *is*
constructively valid, and what Bishop proves, are:

1. the **approximate intermediate value theorem**: for every `ε > 0` one can
   *compute* a point `x ∈ [a,b]` with `|f x| ≤ ε`, provided `f` comes with a
   modulus of uniform continuity `ω`;
2. the **exact intermediate value theorem** for functions that are, in an explicit
   quantitative sense, non-constant (here: with a positive lower slope bound `c`),
   together with an explicit modulus for the root.

Both are proved below.  The approximate root is produced by an entirely explicit
finite search on the grid `a + k(b-a)/N`, `0 ≤ k ≤ N`, where `N` is any integer with
`(b-a)/N ≤ ω ε`; the witness is the *largest* grid index at which `f` is `≤ 0`.

The final theorem `exists_reg_root` presents the root of such a function as a
Bishop real (a regular sequence of rationals) whose rational approximations are
explicitly grid points of the above finite search.
-/


open Bishop

open Set

theorem Bishop.HasModulusOn.continuousOn{f : ℝ → ℝ} {s : Set ℝ} {ω : ℝ → ℝ}
    (hω : HasModulusOn f s ω) : ContinuousOn f s := by sorry
