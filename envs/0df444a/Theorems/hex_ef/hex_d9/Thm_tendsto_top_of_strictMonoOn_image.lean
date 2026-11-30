-- Prove2me | Theorems.hex_ef.hex_d9.Thm_tendsto_top_of_strictMonoOn_image
-- name    : tendsto_top_of_strictMonoOn_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:38:24.215548+00:00
-- url     : https://prove2.me/theorems/efd95f65-19c7-4341-afca-3571566b777e
-- title:
--   tendsto top of strict Mono On image: tendsto top of strict Mono On image
-- statement:
--   A strictly monotone map of `Ioo p v` onto `Ioo q w` tends to `w` at the top end.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TransitionMono.lean#L25-L33
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TransitionMono.lean#L25-L33

import Mathlib
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
set_option autoImplicit true
open Set Filter Topology

theorem tendsto_top_of_strictMonoOn_image {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictMonoOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[<] v) (𝓝 w) := by sorry
