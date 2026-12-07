-- Prove2me | Theorems.hex_f0.hex_92.Thm_GlobalTheory_ConeBound_coneIntegrand_bound
-- name    : GlobalTheory.ConeBound.coneIntegrand_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:26:08.029686+00:00
-- url     : https://prove2.me/theorems/f092692f-8bd3-51ec-b8fa-6bab4167d103
-- title:
--   Cone Bound: cone Integrand bound
-- statement:
--   The Cone Bound construction uses the cone Integrand bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationStabilizerIntegral.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationStabilizerIntegral.lean#L18-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrableStatement
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteDecompositionStableStatement
import Definitions.hex_7c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzLocalEvalStatement
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerIntegral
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
open GlobalTheory GlobalTheory.ConeBound

theorem GlobalTheory.ConeBound.coneIntegrand_bound : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')),
      ∃ A : (AE F E)ˣ → ℝ, Integrable A μ ∧ ∀ (k : K) (l : (AE F E)ˣ) (y : Fin b × Fin (b + a') → AF F),
        ‖e (G.M.co.rho B.ψ (shiftA H H' l) (om (k.1, 1) Ψ)) y * (X.ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ ((b + 2 - a') / 2)‖ ≤ A l := by sorry
