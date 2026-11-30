-- Prove2me | Theorems.hex_dc.hex_70.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_glEmbMat__3fd53d90a4d9
-- name    : P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_glEmbMat__3fd53d90a4d9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:02.711133+00:00
-- url     : https://prove2.me/theorems/dc70d8a9-54c1-5b9d-b931-1ec0faf824b2
-- title:
--   P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det gl Emb Mat  3fd53d90a4d9: P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det gl Emb Mat  3fd53d90a4d9
-- statement:
--   The P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det gl Emb Mat  3fd53d90a4d9 construction uses the P2 M Positivity Theory Rg Ud Form U Lift2 Tr M det gl Emb Mat  3fd53d90a4d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L111-L116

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

theorem P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_glEmbMat__3fd53d90a4d9 (n : ℕ) (A : Matrix (Fin n) (Fin n) k) : (glEmbMat k n A).det = A.det := by sorry

alias «PositivityTheory».«RgUd».«Form».«U».«Lift2».«TrM».«det_glEmbMat'» := P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_det_glEmbMat__3fd53d90a4d9
