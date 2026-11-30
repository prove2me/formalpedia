-- Prove2me | Theorems.hex_e2.hex_c8.Thm_overlap_component_outer_Ioo
-- name    : overlap_component_outer_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:22.488264+00:00
-- url     : https://prove2.me/theorems/e2c81fa5-0d28-430a-b0ac-fe9070567b6a
-- title:
--   overlap component outer Ioo: overlap component outer Ioo
-- statement:
--   **Outer-overlap lemma, interior-chart case.** If `U` has target `Ioo u v` and
--   overlaps `V`, the image under `U` of any connected component of the overlap is an
--   end-segment `Ioo p v` or `Ioo u q`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L330-L358
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L330-L358

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem overlap_component_outer_Ioo [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal) {u v : NNReal}
    (hUt : U.target = Ioo u v)
    (hV : IsConnected V.source)
    (hVU : (V.source \ U.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    (∃ p, u ≤ p ∧ p < v ∧ U '' connectedComponentIn (U.source ∩ V.source) x = Ioo p v) ∨
    (∃ q, u < q ∧ q ≤ v ∧ U '' connectedComponentIn (U.source ∩ V.source) x = Ioo u q) := by sorry
