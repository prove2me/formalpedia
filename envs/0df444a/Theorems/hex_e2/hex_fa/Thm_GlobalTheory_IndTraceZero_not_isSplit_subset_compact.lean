-- Prove2me | Theorems.hex_e2.hex_fa.Thm_GlobalTheory_IndTraceZero_not_isSplit_subset_compact
-- name    : GlobalTheory.IndTraceZero.not_isSplit_subset_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:02.928307+00:00
-- url     : https://prove2.me/theorems/e2fa68ac-0db2-5630-94db-0c41577151c3
-- title:
--   Ind Trace Zero: not is Split subset compact
-- statement:
--   The Ind Trace Zero construction uses the not is Split subset compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceVanishes.lean#L48-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PseudocoefficientTraceVanishes.lean#L48-L71

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_19.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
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
open GlobalTheory.HCChar GlobalTheory.Orb GlobalTheory.FlagLeviGroup
open GlobalTheory GlobalTheory.IndTraceZero
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : GlobalTheory.RealInd.Flag n a}

theorem GlobalTheory.IndTraceZero.not_isSplit_subset_compact (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) (ha : a ≠ 0) {K : Set (UJ ε)}
    (hK : IsCompact K) (h : ∀ r : ℝ, ∃ t ∈ K, IsSplit ε W (fun _ => r) t) : False := by sorry
