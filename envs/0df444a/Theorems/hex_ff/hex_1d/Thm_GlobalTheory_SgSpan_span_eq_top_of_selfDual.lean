-- Prove2me | Theorems.hex_ff.hex_1d.Thm_GlobalTheory_SgSpan_span_eq_top_of_selfDual
-- name    : GlobalTheory.SgSpan.span_eq_top_of_selfDual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:06:30.802166+00:00
-- url     : https://prove2.me/theorems/ff1dec85-1341-4adb-9b43-d95222190b4f
-- title:
--   Sg Span: span eq top of self Dual
-- statement:
--   The Sg Span construction uses the span eq top of self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanEqTopOfSelfDual.lean#L25-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanEqTopOfSelfDual.lean#L25-L59

import Mathlib
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FullySplitStabilizers
import Definitions.hex_d8.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianMassFormula
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.SgSpan

theorem GlobalTheory.SgSpan.span_eq_top_of_selfDual : ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)), (∀ x : 𝓞 E, IsIntegral ℤ (σ (x : E))) → GlobalTheory.SgGlob.SelfDual σ J Λ → Submodule.span E (Λ : Set (Fin n → E)) = ⊤ := by sorry
