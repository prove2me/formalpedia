-- Prove2me | Theorems.hex_f3.hex_61.Thm_LateralTheory_CohomologicalPurity_Thom_ActPf_actSp_incl
-- name    : LateralTheory.CohomologicalPurity.Thom.ActPf.actSp_incl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:55:21.632638+00:00
-- url     : https://prove2.me/theorems/f3619662-ac0c-5807-8f54-b9b5db1319ce
-- title:
--   Act Pf: act Sp incl
-- statement:
--   The Act Pf construction uses the act Sp incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafActPf.lean#L117-L120

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a5.hex_6a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafActPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.ActPf
variable {d : ℕ} {A : Type} [CommRing A]

theorem LateralTheory.CohomologicalPurity.Thom.ActPf.actSp_incl (M : Matrix (Fin d) (Fin d) A) (hM : IsUnit M.det) {E : Spc}
    (a : E ⟶ Pj (d + 1) 1) (b : E ⟶ sp A) :
    actSp M hM le_rfl a b ≫ Pj.incl (d + 1) = actSp M hM (Nat.zero_le 1) (a ≫ Pj.incl (d + 1)) b := by sorry
