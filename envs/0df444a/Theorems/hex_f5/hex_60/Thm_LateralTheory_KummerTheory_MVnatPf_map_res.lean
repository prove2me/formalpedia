-- Prove2me | Theorems.hex_f5.hex_60.Thm_LateralTheory_KummerTheory_MVnatPf_map_res
-- name    : LateralTheory.KummerTheory.MVnatPf.map_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:52.928415+00:00
-- url     : https://prove2.me/theorems/f560c7cc-d06c-58b3-afb2-af459229e76a
-- title:
--   MVnat Pf: map res
-- statement:
--   The MVnat Pf construction uses the map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/MVnatPf.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/MVnatPf.lean#L16-L19

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_33.hex_4e.Def_Development_EtaleCohomology_KummerTheory_MVnatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.MVnatPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.MVnatPf.map_res {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {A B : Scheme.{0}} (g : A ⟶ B) (x : Sec F B) :
    Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) := by sorry
