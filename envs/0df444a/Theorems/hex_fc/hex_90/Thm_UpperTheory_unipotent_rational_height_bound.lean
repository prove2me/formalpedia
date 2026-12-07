-- Prove2me | Theorems.hex_fc.hex_90.Thm_UpperTheory_unipotent_rational_height_bound
-- name    : UpperTheory.unipotent_rational_height_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:21:41.55075+00:00
-- url     : https://prove2.me/theorems/fc90d712-618c-573a-ae12-929521dfae5f
-- title:
--   Upper Theory: unipotent rational height bound
-- statement:
--   The Upper Theory construction uses the unipotent rational height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentRationalHeightBound.lean#L102-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentRationalHeightBound.lean#L102-L184

import Mathlib
import Definitions.hex_9b.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_CompactAdeleNormBounded
import Definitions.hex_1f.hex_3b.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewUnitaryReductionTheory
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_e9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMem
import Definitions.hex_6a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentity
import Definitions.hex_4c.hex_47.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentRationalHeightBound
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
open GlobalTheory.ConeSmallUnf
open GlobalTheory.LeviDecomp

theorem UpperTheory.unipotent_rational_height_bound :
    GlobalTheory.Published.SiegelSetUnitary → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁)
                 (r s r₁ s₁ i₀ i₁ : ℕ), B.IsGood σ → W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ →
                 ∃ M : ℕ, ∀ C : Set (UA σ W.J), IsCompact C → ∃ c : ℝ, ∀ γ ∈ ratU σ W.J, ∀ u ∈ unip σ W H',
                   ∀ (t : (AE F E)ˣ) (h₁ : UA σ W₁.J) (m : UA σ W.J), IsLevi (W₁ := W₁) H' t h₁ m → ∀ κ ∈ C, γ = u * m * κ →
                     ∃ δ ∈ ratU σ W₁.J, (ht (δ * h₁) : ℝ) * (absE F E t : ℝ) ^ M ≤ c := by sorry
