-- Prove2me | Theorems.hex_db.hex_ec.Thm_eq_end_segment_of_closure_not_subset_Ioo
-- name    : eq_end_segment_of_closure_not_subset_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:29.581029+00:00
-- url     : https://prove2.me/theorems/dbecb511-4406-4844-9fda-bfc1b7fd7e3f
-- title:
--   eq end segment of closure not subset Ioo: eq end segment of closure not subset Ioo
-- statement:
--   A nonempty open connected subset of `Ioo u v ⊆ ℝ≥0` whose closure is not contained in
--   `Ioo u v` is an end-segment: `Ioo p v` or `Ioo u q`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L231-L281
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L231-L281

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem eq_end_segment_of_closure_not_subset_Ioo {u v : NNReal} {A : Set NNReal}
    (hA : A ⊆ Ioo u v) (hAo : IsOpen A) (hAc : IsConnected A)
    (hesc : ¬ closure A ⊆ Ioo u v) :
    (∃ p, u ≤ p ∧ p < v ∧ A = Ioo p v) ∨ (∃ q, u < q ∧ q ≤ v ∧ A = Ioo u q) := by sorry
