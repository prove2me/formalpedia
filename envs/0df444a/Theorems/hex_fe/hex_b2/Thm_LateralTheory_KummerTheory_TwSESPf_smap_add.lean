-- Prove2me | Theorems.hex_fe.hex_b2.Thm_LateralTheory_KummerTheory_TwSESPf_smap_add
-- name    : LateralTheory.KummerTheory.TwSESPf.smap_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:19.248537+00:00
-- url     : https://prove2.me/theorems/feb2f09d-66e5-5113-b396-c6676f7caffb
-- title:
--   Tw SESPf: smap add
-- statement:
--   The Tw SESPf construction uses the smap add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSESPf.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSESPf.lean#L8-L11

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_7c.hex_6f.Def_Development_EtaleCohomology_KummerTheory_TwSESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSESPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.TwSESPf.smap_add {R : Type} [CommRing R] {F G : Shv R} (f g : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (f + g) x = Sec.map f x + Sec.map g x := by sorry
