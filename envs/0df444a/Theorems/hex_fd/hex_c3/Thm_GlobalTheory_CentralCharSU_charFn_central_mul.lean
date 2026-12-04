-- Prove2me | Theorems.hex_fd.hex_c3.Thm_GlobalTheory_CentralCharSU_charFn_central_mul
-- name    : GlobalTheory.CentralCharSU.charFn_central_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:15:46.560173+00:00
-- url     : https://prove2.me/theorems/fdc329dc-443b-5cde-abb3-3fb650a85c30
-- title:
--   Central Char SU: char Fn central mul
-- statement:
--   The Central Char SU construction uses the char Fn central mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L60-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L60-L114

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_64.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparableCharpolyConstSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.CentralCharSU
attribute [local instance] GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special

theorem GlobalTheory.CentralCharSU.charFn_central_mul : ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Measure (SUJ ε)) [μ.IsHaarMeasure] (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V))
    (h : IsURepOn (SUset ε) π) (Θ : SUJ ε → ℂ), IsCharFn (suMat ε) μ (suRep h) Θ → ∀ (c : SUJ ε) (ζ χ : ℂ),
    suMat ε c = ζ • (1 : Matrix (Fin n) (Fin n) ℂ) → χ ≠ 0 → (∀ v, suRep h c v = χ • v) →
    ∀ g : SUJ ε, IsRegSS (suMat ε g) → Θ (c * g) = χ * Θ g := by sorry
