-- Prove2me | Theorems.hex_e3.hex_bf.Thm_GlobalTheory_LieRead_CovolBasis_iSup_norm_det_submatrix
-- name    : GlobalTheory.LieRead.CovolBasis.iSup_norm_det_submatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:35:04.374903+00:00
-- url     : https://prove2.me/theorems/e3bf2217-8060-5500-ba9b-0a39edc487e0
-- title:
--   Covol Basis: i Sup norm det submatrix
-- statement:
--   The Covol Basis construction uses the i Sup norm det submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L25-L39

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Matrix
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.CovolBasis

theorem GlobalTheory.LieRead.CovolBasis.iSup_norm_det_submatrix {C : Type} [NormedField C] {g : ℕ} (H : Matrix (Fin g) (Fin g) C) :
    (⨆ σ : Fin g → Fin g, ‖(H.submatrix σ id).det‖) = ‖H.det‖ := by sorry
