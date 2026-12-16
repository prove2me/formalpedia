-- Prove2me | Theorems.hex_ef.hex_03.Thm_GlobalTheory_MixXEvUniq_evAt_zero_comp_eq_of_exp_phase_mul
-- name    : GlobalTheory.MixXEvUniq.evAt_zero_comp_eq_of_exp_phase_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:06:39.170619+00:00
-- url     : https://prove2.me/theorems/ef032ebf-195c-57ad-ad9e-90d8f894cfb2
-- title:
--   Mix XEv Uniq: ev At zero comp eq of exp phase mul
-- statement:
--   The Mix XEv Uniq construction uses the ev At zero comp eq of exp phase mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneSeesaw.lean#L309-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneSeesaw.lean#L309-L325

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixXEvUniq
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n n₁ d : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {W : Spc F E d}

theorem GlobalTheory.MixXEvUniq.evAt_zero_comp_eq_of_exp_phase_mul (M : Model σ X W) (M₁ : Model σ X₁ W) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (H : Plane E n n₁)
    (S : Fn F n d →ₗ[ℂ] Fn F n₁ d)
    (hS : ∀ z, ∀ Φ ∈ schA F (Fin n × Fin d), S (M.co.rho ψ (incM F H.ι * z * (incM F (1 : Matrix (Fin d) (Fin d) E))ᵀ) Φ) =
      M₁.co.rho ψ z (S Φ))
    (hI : ∀ u ∈ {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z}, ∀ Φ ∈ schA F (Fin n × Fin d), S (M.co.rho ψ u Φ) = S Φ)
    (w : (Fin n × Fin d → AF F) × (Fin n × Fin d → AF F))
    (hw : ∃ (u : Fin d → AE F E) (m : Matrix (Fin n₁) (Fin d) (AE F E)), (M₁.co.e m).1 = 0 ∧ ∀ φ : Fn F n d,
          schr ψ w φ = M.co.rho ψ (Matrix.vecMulVec (incV F H.x) u) (M.co.rho ψ (incM F H.ι * m) φ))
    (Φ : Fn F n d) (hΦ : Φ ∈ schA F (Fin n × Fin d)) :
    (ev0 F (Fin n₁ × Fin d) ∘ₗ S) (schr ψ w Φ) = (ev0 F (Fin n₁ × Fin d) ∘ₗ S) Φ := by sorry
