-- Prove2me | Theorems.hex_f6.hex_31.Thm_GlobalTheory_SplitCriterion_mem_of_smul_eq
-- name    : GlobalTheory.SplitCriterion.mem_of_smul_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:07:34.988103+00:00
-- url     : https://prove2.me/theorems/f631faec-5585-5f29-98ac-8215d3ad8ff6
-- title:
--   Split Criterion: mem of smul eq
-- statement:
--   The Split Criterion construction uses the mem of smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NcardPrimesEqFinrankOfFrobeniusFixes.lean#L12-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NcardPrimesEqFinrankOfFrobeniusFixes.lean#L12-L49

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open scoped Pointwise
open GlobalTheory GlobalTheory.SplitCriterion
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N]

theorem GlobalTheory.SplitCriterion.mem_of_smul_eq (H : Subgroup (N ≃ₐ[K] N)) (𝔭 : HeightOneSpectrum (𝓞 K))
    (h : ∀ σ, GlobalTheory.NT.IsFrob N 𝔭 σ → σ ∈ H) (P : Ideal (𝓞 N)) [hP : P.IsPrime] [hPo : P.LiesOver 𝔭.asIdeal]
    (τ : N ≃ₐ[K] N) (hτ : τ • P = P) : τ ∈ H := by sorry
