-- Prove2me | Theorems.hex_e4.hex_0a.Thm_GlobalTheory_DiffQuot_orbit_hasDerivAt
-- name    : GlobalTheory.DiffQuot.orbit_hasDerivAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:21.900228+00:00
-- url     : https://prove2.me/theorems/e40a0951-35c6-4a00-9eb9-1a682d524107
-- title:
--   Diff Quot: orbit has Deriv At
-- statement:
--   The Diff Quot construction uses the orbit has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L338-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L338-L359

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

theorem GlobalTheory.DiffQuot.orbit_hasDerivAt {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn (GG k r) σ) {x : H} (hx : IsSmoothVec σ x)
    {X : Mat k r} (hX : InLieHpk k r X) (t : ℝ) :
    HasDerivAt (fun u : ℝ => σ (NormedSpace.exp ((u : ℂ) • X)) x)
      (σ (NormedSpace.exp ((t : ℂ) • X)) (dsig σ X x)) t := by sorry
