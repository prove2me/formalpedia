-- Prove2me | Theorems.hex_e0.hex_a6.Thm_GlobalTheory_QhtUnip_gram_basQ
-- name    : GlobalTheory.QhtUnip.gram_basQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:59:16.093333+00:00
-- url     : https://prove2.me/theorems/e0a6682b-bf1d-531c-898f-d61a88bfca0e
-- title:
--   Qht Unip: gram bas Q
-- statement:
--   The Qht Unip construction uses the gram bas Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordsPreserveGramMatrix.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordsPreserveGramMatrix.lean#L11-L20

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetAdaptedBasisStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisGramEqStatement
import Definitions.hex_61.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrix
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
open GlobalTheory GlobalTheory.QhtUnip

theorem GlobalTheory.QhtUnip.gram_basQ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ e, σ (σ e) = e) (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ) (hW : W.IsSkew σ B r s)
    (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ) (hA : H.IsAdapted σ B W W₁ i₀ i₁) :
    (basQ H)ᵀ * W.J * (basQ H).map σ = (gI W₁.J).submatrix (ixE m) (ixE m) := by sorry
