-- Prove2me | Theorems.hex_ed.hex_3e.Thm_GlobalTheory_Published_TemperedSub_isIndModel_self
-- name    : GlobalTheory.Published.TemperedSub.isIndModel_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:50:49.443694+00:00
-- url     : https://prove2.me/theorems/ed3ea935-990f-51a5-922c-b7b0a57143cd
-- title:
--   Tempered Sub: is Ind Model self
-- statement:
--   The Tempered Sub construction uses the is Ind Model self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L19-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L19-L48

import Mathlib
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentation
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedSub
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.TemperedSub.isIndModel_self {j : Fin a → ℕ} {W : Flag n a} (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}
    (hσ : IsURepOn (mats (leviOne ε W)) σ) (s : Fin a → ℂ) (μ : Measure ↥(KG ε ⊓ leviOne ε W))
    [IsProbabilityMeasure μ] :
    IsIndModel (leviOne ε W) (KG ε ⊓ leviOne ε W) μ (indFun (leviOne ε W) j W σ s) σ
      (LinearMap.proj 1 ∘ₗ Submodule.subtype _) := by sorry
