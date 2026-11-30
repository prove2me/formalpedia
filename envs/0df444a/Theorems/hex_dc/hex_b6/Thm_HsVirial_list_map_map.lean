-- Prove2me | Theorems.hex_dc.hex_b6.Thm_HsVirial_list_map_map
-- name    : HsVirial.list_map_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:36.53597+00:00
-- url     : https://prove2.me/theorems/dcb678d9-6298-555d-a47c-d14244ece07a
-- title:
--   Hs Virial: list map map
-- statement:
--   The Hs Virial construction uses the list map map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L46-L52
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L46-L52

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.list_map_map {X Y Z : Type} (xs : List X) (f : X -> Y)
    (g : Y -> Z) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by sorry
