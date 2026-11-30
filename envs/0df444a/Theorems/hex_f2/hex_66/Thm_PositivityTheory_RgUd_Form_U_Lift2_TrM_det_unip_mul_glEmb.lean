-- Prove2me | Theorems.hex_f2.hex_66.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_unip_mul_glEmb
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.det_unip_mul_glEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:48:09.216128+00:00
-- url     : https://prove2.me/theorems/f266acfa-cb71-526d-914a-eddc1512ecf5
-- title:
--   Tr M: det unip mul gl Emb
-- statement:
--   The Tr M construction uses the det unip mul gl Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L166-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L166-L168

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

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.det_unip_mul_glEmb (n : ℕ) (x : Fin n → k) (g : GL (Fin n) k) :
    GeneralLinearGroup.det (unip k n (Multiplicative.ofAdd x) * glEmb k n g) = GeneralLinearGroup.det g := by sorry
