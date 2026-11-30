-- Prove2me | Theorems.hex_fb.hex_ec.Thm_GlobalTheory_JR_GLift_coe_emb_inv
-- name    : GlobalTheory.JR.GLift.coe_emb_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T17:31:55.496319+00:00
-- url     : https://prove2.me/theorems/fbec6200-d812-4b98-aa55-15edbb07915b
-- title:
--   GLift: coe emb inv
-- statement:
--   The GLift construction uses the coe emb inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PreimageDiagOneGeneralLinearEmbeddingIntegralGLS.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PreimageDiagOneGeneralLinearEmbeddingIntegralGLS.lean#L28-L31

import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMulApplyLeOne
import Definitions.hex_81.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PreimageDiagOneGeneralLinearEmbeddingIntegralGLS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.GLift

theorem GlobalTheory.JR.GLift.coe_emb_inv {F : Type} [CommRing F] {r : ℕ} (g : GL (Fin r) F) :
    (((GlobalTheory.JR.Step.emb r F g)⁻¹ : GL (Fin (r + 1)) F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      GlobalTheory.JR.Step.embHom r F ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) := by sorry
