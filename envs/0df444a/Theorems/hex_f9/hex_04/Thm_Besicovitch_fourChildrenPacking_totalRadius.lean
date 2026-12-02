-- Prove2me | Theorems.hex_f9.hex_04.Thm_Besicovitch_fourChildrenPacking_totalRadius
-- name    : Besicovitch.fourChildrenPacking_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:42.403019+00:00
-- url     : https://prove2.me/theorems/f904bd15-ea96-52c2-8c37-b3378e8575b0
-- title:
--   Besicovitch: four Children Packing total Radius
-- statement:
--   The total radius of the four-child packing is the sum of the two sibling lengths.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L89-L115
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L89-L115

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.fourChildrenPacking_totalRadius
    (configuration : SixPointConfiguration E) {L M x y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1) :
    (fourChildrenPacking configuration hLdist hMdist hL hx_lower hx_upper hM hy_lower
      hy_upper).totalRadius = L + M := by sorry
