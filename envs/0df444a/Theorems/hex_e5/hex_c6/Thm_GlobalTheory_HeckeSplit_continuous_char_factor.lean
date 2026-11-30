-- Prove2me | Theorems.hex_e5.hex_c6.Thm_GlobalTheory_HeckeSplit_continuous_char_factor
-- name    : GlobalTheory.HeckeSplit.continuous_char_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:59:53.941984+00:00
-- url     : https://prove2.me/theorems/e5c69f8a-1890-517a-81bc-7c9678097293
-- title:
--   Hecke Split: continuous char factor
-- statement:
--   The Hecke Split construction uses the continuous char factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIdeleCharLocalFactorization.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIdeleCharLocalFactorization.lean#L132-L133

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_51.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
open Filter Topology
open GlobalTheory GlobalTheory.HeckeSplit
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.HeckeSplit.continuous_char_factor : ∀ (L : Type) [Field L] [NumberField L] (χ : Ideles L →* ℂˣ), Continuous χ → (∀ᶠ v in Filter.cofinite, UnrAt χ v) ∧ (∀ v : HeightOneSpectrum (𝓞 L), ∃ n : ℕ, ∀ x : (v.adicCompletion L)ˣ, Valued.v ((x : v.adicCompletion L) - 1) ≤ WithZero.exp (-(n : ℤ)) → χ (localIdele L v x) = 1) ∧ ∀ (x : Ideles L) (S : Finset (HeightOneSpectrum (𝓞 L))), (∀ v ∉ S, χ (localIdele L v (finPart L v x)) = 1) → χ x = χ (infIdele L (infPart L x)) * ∏ v ∈ S, χ (localIdele L v (finPart L v x)) := by sorry
