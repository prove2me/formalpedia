-- Prove2me | Theorems.hex_ec.hex_3a.Thm_GlobalTheory_LatDom_covol_eq
-- name    : GlobalTheory.LatDom.covol_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:24:57.782028+00:00
-- url     : https://prove2.me/theorems/ec3a5be6-3f0a-5315-a78e-8750b3f5cf0a
-- title:
--   Lat Dom: covol eq
-- statement:
--   The Lat Dom construction uses the covol eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L400-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L400-L439

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
open scoped Pointwise

theorem GlobalTheory.LatDom.covol_eq (Λ : Submodule (𝓞 E) (Fin j → E)) (hΛ : Submodule.IsLattice E Λ) (ν : Measure (MatInf E j))
    (hν : ∀ γ ∈ autSub Λ, ν.map (fun x => emb γ * x) = ν) (h0 : ν {g | 0 < detNorm E j g}ᶜ = 0)
    (A : Set (MatInf E j)) (hA : MeasurableSet A) (hAX : A ⊆ {g | 0 < detNorm E j g})
    (hinv : ∀ γ ∈ autGL E j Λ, ∀ g ∈ A, γ * g ∈ A) : covol (autGL E j Λ) ν A = ν (A ∩ dom Λ) := by sorry
