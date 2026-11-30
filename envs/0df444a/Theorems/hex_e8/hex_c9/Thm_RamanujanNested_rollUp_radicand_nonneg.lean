-- Prove2me | Theorems.hex_e8.hex_c9.Thm_RamanujanNested_rollUp_radicand_nonneg
-- name    : RamanujanNested.rollUp_radicand_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:45.498845+00:00
-- url     : https://prove2.me/theorems/e8c9a49c-4678-4338-81c5-d8074b87da02
-- title:
--   Ramanujan Nested: roll Up radicand nonneg
-- statement:
--   **Lemma 1, the real content.** If `a 1 ≥ -A₋` and the inner value one layer
--   down is bounded by `r* = rStar A` (which holds unconditionally by
--   `rollUp_bounded`, given only `a k ≤ A`), and `A₋ ≤ 1/r*`, then the radicand
--   `1 + a 1 * inner` used to compute the next layer is nonnegative. This is
--   exactly the paper's claim: "the condition ensures that the radicand
--   `1 + a_k R_{k+1}` remains nonnegative for all admissible values of `R_{k+1}`
--   bounded by `r*`."
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ControlledNegative.lean#L30-L49
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ControlledNegative.lean#L30-L49

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_radicand_nonneg {A Aneg T : ℝ} (hA : 0 ≤ A) (hAneg : 0 ≤ Aneg)
    (hbound : Aneg ≤ 1 / rStar A) (hT0 : 0 ≤ T) (hTA : T ≤ rStar A) :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, -Aneg ≤ a k) → (∀ k, a k ≤ A) →
      0 ≤ 1 + a 1 * rollUp (fun k => a (k + 1)) T d := by sorry
