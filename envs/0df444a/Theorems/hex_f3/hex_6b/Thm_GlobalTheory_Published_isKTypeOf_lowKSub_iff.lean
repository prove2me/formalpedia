-- Prove2me | Theorems.hex_f3.hex_6b.Thm_GlobalTheory_Published_isKTypeOf_lowKSub_iff
-- name    : GlobalTheory.Published.isKTypeOf_lowKSub_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:49.955441+00:00
-- url     : https://prove2.me/theorems/f36b907a-5e61-5f35-b789-71d169fba635
-- title:
--   Published: is KType Of low KSub iff
-- statement:
--   The Published construction uses the is KType Of low KSub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesLowestKTypeOfClassification.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesLowestKTypeOfClassification.lean#L21-L43

import Mathlib
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesLowestKTypeOfClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.isKTypeOf_lowKSub_iff {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} :
    IsKTypeOf ε σ (lowK ε lam) (lowKSub ε lam σ) ↔ ∃! S : Submodule ℂ H, IsKTypeOf ε σ (lowK ε lam) S := by sorry
