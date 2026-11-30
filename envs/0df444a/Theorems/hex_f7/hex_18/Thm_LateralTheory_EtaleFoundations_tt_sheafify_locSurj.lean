-- Prove2me | Theorems.hex_f7.hex_18.Thm_LateralTheory_EtaleFoundations_tt_sheafify_locSurj
-- name    : LateralTheory.EtaleFoundations.tt_sheafify_locSurj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:34.977272+00:00
-- url     : https://prove2.me/theorems/f718b506-438b-5393-a76d-433000d0e3ab
-- title:
--   Etale Foundations: tt sheafify loc Surj
-- statement:
--   The Etale Foundations construction uses the tt sheafify loc Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfLoc.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTensExPfLoc.lean#L9-L14

import Definitions.hex_f2.hex_53.Def_Development_EtaleCohomology_TateTwists_TtTensExPf
import Definitions.hex_67.hex_fe.Def_Development_EtaleCohomology_TateTwists_TtTensExPfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.tt_sheafify_locSurj (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) (U : Scheme.{0})
    (y : ((presheafToSheaf Scheme.etaleTopology.{0} _).obj P).obj.obj (op U)) :
    Loc U fun V g => ∃ x, ((toSheafify Scheme.etaleTopology.{0} P).app (op V)).hom x =
      (((presheafToSheaf Scheme.etaleTopology.{0} _).obj P).obj.map g.op).hom y := by sorry
