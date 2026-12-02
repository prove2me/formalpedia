-- Prove2me | Theorems.hex_e4.hex_8f.Thm_Besicovitch_blueSiblingRedTrianglePacking_totalRadius
-- name    : Besicovitch.blueSiblingRedTrianglePacking_totalRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:06.266078+00:00
-- url     : https://prove2.me/theorems/e48f004b-a3b2-5d0c-a003-a6fa029e4e4d
-- title:
--   Besicovitch: blue Sibling Red Triangle Packing total Radius
-- statement:
--   The total radius of support `76` is the sibling length plus red semiperimeter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L226-L255
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L226-L255

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.blueSiblingRedTrianglePacking_totalRadius
    (configuration : SixPointConfiguration E) {M y : ℝ}
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueSiblingRedTrianglePacking configuration hMdist hM hy_lower hy_upper hredLeft
      hredRight).totalRadius = M +
      (dist (configuration .red .root) (configuration .red .left) +
        dist (configuration .red .root) (configuration .red .right) +
        dist (configuration .red .left) (configuration .red .right)) / 2 := by sorry
