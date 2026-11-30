-- Prove2me | Theorems.hex_df.hex_0b.Thm_overlap_mono_on
-- name    : overlap_mono_on
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:33.786258+00:00
-- url     : https://prove2.me/theorems/df0b93f2-2ddd-5b16-af0f-324b341c9bc7
-- title:
--   overlap mono on: overlap mono on
-- statement:
--   Component version of `overlap_mono`: on a subset `W` of the overlap whose images are
--   `Ioo p r` and `Ioo q w`, with the `r`-end interior to `a.target`, the `q`-end interior to
--   `b.target`, and `r` not in the image of the full overlap, the transition is increasing.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L33-L121
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L33-L121

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem overlap_mono_on [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    {W : Set M} (hW : W ⊆ a.source ∩ b.source)
    {p r q w : NNReal}
    (ha : a '' W = Ioo p r)
    (hb : b '' W = Ioo q w)
    (hr : r ∈ a.target) (hq : q ∈ b.target)
    (hrS : r ∉ a '' (a.source ∩ b.source)) :
    ∀ x ∈ W, ∀ y ∈ W, a x < a y → b x < b y := by sorry
