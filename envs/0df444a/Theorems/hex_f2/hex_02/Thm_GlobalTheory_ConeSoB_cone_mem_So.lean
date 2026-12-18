-- Prove2me | Theorems.hex_f2.hex_02.Thm_GlobalTheory_ConeSoB_cone_mem_So
-- name    : GlobalTheory.ConeSoB.cone_mem_So
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:41.181306+00:00
-- url     : https://prove2.me/theorems/f202d563-9b00-5491-9143-409d3aa0c88f
-- title:
--   Cone So B: cone mem So
-- statement:
--   The Cone So B construction uses the cone mem So property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeMemSo.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeMemSo.lean#L15-L51

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_63.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerEigenStatement
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerThetaStatement
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMemSo
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open GlobalTheory GlobalTheory.ConeSoB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSoB.cone_mem_So (hP : GlobalTheory.FunPr.Hypotheses₂) (B : Base F E) {a b : ℕ} (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)) (hC : CfgB B G G₁ H H') (e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b))
    (he' : IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e') (K : Subgroup (UA σ G.V'.J)) (μK : Measure K)
    (μ : Measure (AE F E)ˣ) (hK : IsStab B K) (hμK : μK.IsHaarMeasure) (hμ : μ.IsHaarMeasure) (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W)
    (hT : IsTriple B G X om om') (hT₁ : IsTriple B G₁ X om₁ om₁') :
    ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, IntOK B G.M' om' e' K μK μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) Φ' ∧
      cone B G.M' om' e' K μK μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) Φ' ∈ G₁.M'.So B.ψ B.τ₁ := by sorry
