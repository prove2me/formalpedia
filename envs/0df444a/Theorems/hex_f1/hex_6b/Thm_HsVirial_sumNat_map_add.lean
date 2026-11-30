-- Prove2me | Theorems.hex_f1.hex_6b.Thm_HsVirial_sumNat_map_add
-- name    : HsVirial.sumNat_map_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:37.938289+00:00
-- url     : https://prove2.me/theorems/f16ba380-fcf2-561f-b70a-c2c1c96051fe
-- title:
--   Hs Virial: sum Nat map add
-- statement:
--   The Hs Virial construction uses the sum Nat map add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L54-L60
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L54-L60

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumNat_map_add {X : Type} (xs : List X) (f g : X -> Nat) :
    sumNat (xs.map (fun x => f x + g x)) =
      sumNat (xs.map f) + sumNat (xs.map g) := by sorry
