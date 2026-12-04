-- Prove2me | Theorems.hex_e1.hex_ff.Thm_GlobalTheory_MatrixCoeffAgree_hasDerivAt_orbit
-- name    : GlobalTheory.MatrixCoeffAgree.hasDerivAt_orbit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:16:53.74008+00:00
-- url     : https://prove2.me/theorems/e1fffc1d-e1bd-5764-ae55-a63a2045c5e5
-- title:
--   Matrix Coeff Agree: has Deriv At orbit
-- statement:
--   The Matrix Coeff Agree construction uses the has Deriv At orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothIntertwinerExtension.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothIntertwinerExtension.lean#L31-L44

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.MatrixCoeffAgree
open scoped ContDiff
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.MatrixCoeffAgree.hasDerivAt_orbit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E)} (hσ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) σ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) {z : E}
    (h0 : HasDerivAt (fun s : ℝ => σ (NormedSpace.exp (s • X)) z) (dRep σ X z) 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => σ (NormedSpace.exp (s • X)) z) (σ (NormedSpace.exp (t • X)) (dRep σ X z)) t := by sorry
