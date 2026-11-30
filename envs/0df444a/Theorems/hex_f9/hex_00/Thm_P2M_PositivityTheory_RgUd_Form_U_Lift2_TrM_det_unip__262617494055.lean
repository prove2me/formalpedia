-- Prove2me | Theorems.hex_f9.hex_00.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_unip__262617494055
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_unip__262617494055
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:03.081946+00:00
-- url     : https://prove2.me/theorems/f9001511-580f-5a03-8507-ed529ada3235
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det unip  262617494055: P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det unip  262617494055
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det unip  262617494055 construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det unip  262617494055 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L118-L132

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k]

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_unip__262617494055 (n : ℕ) (v : Multiplicative (Fin n → k)) :
    ((unip k n v : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k).det = 1 := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«TrM».«det_unip'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_unip__262617494055
