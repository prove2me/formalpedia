-- Prove2me | Theorems.hex_e3.hex_f1.Thm_GlobalTheory_CuspCompZeroLin_isCuspComp_sub_zero
-- name    : GlobalTheory.CuspCompZeroLin.isCuspComp_sub_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:01.915132+00:00
-- url     : https://prove2.me/theorems/e3f1c80b-6c98-589e-91f9-20a7654e7864
-- title:
--   Cusp Comp Zero Lin: is Cusp Comp sub zero
-- statement:
--   The Cusp Comp Zero Lin construction uses the is Cusp Comp sub zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLinearContinuous.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLinearContinuous.lean#L14-L55

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_03.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLinearContinuous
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory GlobalTheory.CuspCompZeroLin

theorem GlobalTheory.CuspCompZeroLin.isCuspComp_sub_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E),
      GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ (K : Subgroup (GAd σ J)) (S : Finset (Fin r)) (φ₁ φ₂ : GAd σ J → ℂ) (z : ℂ),
        Continuous φ₁ → Continuous φ₂ → (∀ γ ∈ GlobalTheory.AdelicU.ratPts σ J, ∀ g, φ₁ (γ * g) = φ₁ g) →
        (∀ γ ∈ GlobalTheory.AdelicU.ratPts σ J, ∀ g, φ₂ (γ * g) = φ₂ g) →
        GlobalTheory.StdPar.IsCuspComp σ J X Y S K φ₁ 0 → GlobalTheory.StdPar.IsCuspComp σ J X Y S K φ₂ 0 →
        GlobalTheory.StdPar.IsCuspComp σ J X Y S K (fun g => φ₁ g - z * φ₂ g) 0 := by sorry
