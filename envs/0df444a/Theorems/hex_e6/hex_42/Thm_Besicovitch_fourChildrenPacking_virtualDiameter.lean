-- Prove2me | Theorems.hex_e6.hex_42.Thm_Besicovitch_fourChildrenPacking_virtualDiameter
-- name    : Besicovitch.fourChildrenPacking_virtualDiameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:42.102133+00:00
-- url     : https://prove2.me/theorems/e6425ca5-d3ee-5f4a-9dde-ff1bef703fcd
-- title:
--   Besicovitch: four Children Packing virtual Diameter
-- statement:
--   The virtual diameter of the four-child packing is its explicit split minimax.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L131-L292
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L131-L292

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.fourChildrenPacking_virtualDiameter
    (configuration : SixPointConfiguration E) {L M x y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1) :
    (fourChildrenPacking configuration hLdist hMdist hL hx_lower hx_upper hM hy_lower
      hy_upper).virtualDiameter =
      fourChildrenSplitDiameter L M x y
        (dist (configuration .red .left) (configuration .blue .left))
        (dist (configuration .red .left) (configuration .blue .right))
        (dist (configuration .red .right) (configuration .blue .left))
        (dist (configuration .red .right) (configuration .blue .right)) := by sorry
