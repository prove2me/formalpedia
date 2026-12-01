-- Prove2me | Theorems.hex_dc.hex_69.Thm_GreedyUniformity_mixedSpiderArmPattern_eq_iff
-- name    : GreedyUniformity.mixedSpiderArmPattern_eq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:26.948013+00:00
-- url     : https://prove2.me/theorems/dc69db42-b468-4c49-a82d-a71b9783af57
-- title:
--   Greedy Uniformity: mixed Spider Arm Pattern eq iff
-- statement:
--   A complete order has arm pattern S exactly when it chooses the prescribed
--   direction on every arm.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L35-L63
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L35-L63

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderArmPattern_eq_iff
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order) :
    mixedSpiderArmPattern order = S ↔
      (∀ i ∈ S, Precedes order (inner i) (outer i)) ∧
      (∀ i ∉ S, Precedes order (outer i) (inner i)) := by sorry
