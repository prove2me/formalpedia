-- Prove2me | Theorems.hex_de.hex_cc.Thm_GlobalTheory_Alc_eq_of_hcVal_eq
-- name    : GlobalTheory.Alc.eq_of_hcVal_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:23:32.903657+00:00
-- url     : https://prove2.me/theorems/deccc752-2754-570c-a24e-7e32966b4dc4
-- title:
--   Alc: eq of hc Val eq
-- statement:
--   The Alc construction uses the eq of hc Val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqWeightsOfTraceEPowerHighestWeightValueEq.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqWeightsOfTraceEPowerHighestWeightValueEq.lean#L12-L28

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_5f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceEPowerHighestWeightValueGeneratingSeriesStatement
import Definitions.hex_7b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ResidueMultisetEqOfShiftedSeriesEqStatement
import Definitions.hex_59.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfDominantWeightsLowestAlcoveLinkedStatement
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.eq_of_hcVal_eq : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] (N : ℕ) (ν μ : Fin N → ℕ), Antitone ν → Antitone μ → (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ μ ⟨0, h⟩ ≤ ν ⟨0, h⟩ ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) → (∀ j, hcVal k (fun i => (μ i : k)) j = hcVal k (fun i => (ν i : k)) j) → μ = ν := by sorry
