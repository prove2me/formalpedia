-- Prove2me | Theorems.hex_f7.hex_61.Thm_GlobalTheory_HomCovolume_maps_iff
-- name    : GlobalTheory.HomCovolume.maps_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:06.325134+00:00
-- url     : https://prove2.me/theorems/f76143b2-79a3-5f9b-ae19-b0c2c5707ae4
-- title:
--   Hom Covolume: maps iff
-- statement:
--   The Hom Covolume construction uses the maps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L580-L618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L580-L618

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HomCovolume.maps_iff {r s : ℕ} (Λ : Submodule (𝓞 E) (Fin r → E)) (Λ' : Submodule (𝓞 E) (Fin s → E))
    (P : Matrix (Fin r) (Fin r) E) (c : Fin r → FractionalIdeal (𝓞 E)⁰ E)
    (hΛ : ∀ y, y ∈ Λ ↔ ∀ i, (P *ᵥ y) i ∈ c i)
    (P' : Matrix (Fin s) (Fin s) E) (c' : Fin s → FractionalIdeal (𝓞 E)⁰ E) (hP' : P'.det ≠ 0)
    (hc' : ∀ i, c' i ≠ 0) (hΛ' : ∀ y, y ∈ Λ' ↔ ∀ i, (P' *ᵥ y) i ∈ c' i) (T : Matrix (Fin r) (Fin s) E) :
    (∀ y ∈ Λ', T *ᵥ y ∈ Λ) ↔ ∀ i k, (P * T * P'⁻¹) i k ∈ c i / c' k := by sorry
