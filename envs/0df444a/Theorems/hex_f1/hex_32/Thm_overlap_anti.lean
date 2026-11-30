-- Prove2me | Theorems.hex_f1.hex_32.Thm_overlap_anti
-- name    : overlap_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:26.227879+00:00
-- url     : https://prove2.me/theorems/f132dd50-7bfd-458c-ab3b-478ac18dd54d
-- title:
--   overlap anti: overlap anti
-- statement:
--   **End-matching, decreasing case.** Same setting, but now the `p`-end is interior to
--   `a.target` (and the `q`-end interior to `b.target`): the transition is decreasing.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L172-L262
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L172-L262

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem overlap_anti [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    {p r q w : NNReal}
    (ha : a '' (a.source ∩ b.source) = Ioo p r)
    (hb : b '' (a.source ∩ b.source) = Ioo q w)
    (hp : p ∈ a.target) (hq : q ∈ b.target) :
    ∀ x ∈ a.source ∩ b.source, ∀ y ∈ a.source ∩ b.source,
      a x < a y → b y < b x := by sorry
