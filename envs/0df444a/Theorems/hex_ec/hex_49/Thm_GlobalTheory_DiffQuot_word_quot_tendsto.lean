-- Prove2me | Theorems.hex_ec.hex_49.Thm_GlobalTheory_DiffQuot_word_quot_tendsto
-- name    : GlobalTheory.DiffQuot.word_quot_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:56:27.643487+00:00
-- url     : https://prove2.me/theorems/ec4919fa-4701-52ba-8ea5-ab7f9bdd42f3
-- title:
--   Diff Quot: word quot tendsto
-- statement:
--   The Diff Quot construction uses the word quot tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L319-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L319-L336

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_ee.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EquivariantSubspace
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf Filter Topology
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.DiffQuot
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

theorem GlobalTheory.DiffQuot.word_quot_tendsto {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn (GG k r) σ) {x : H} (hx : IsSmoothVec σ x)
    {X : Mat k r} (hX : InLieHpk k r X) (W : List (Mat k r)) (hW : ∀ Y ∈ W, InLieHpk k r Y) :
    Tendsto (fun t : ℝ => dsigW σ W ((t : ℂ)⁻¹ • (σ (NormedSpace.exp ((t : ℂ) • X)) x - x) - dsig σ X x))
      (𝓝[≠] 0) (𝓝 0) := by sorry
