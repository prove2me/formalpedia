-- Prove2me | Theorems.hex_e6.hex_ee.Thm_PositivityTheory_UnitaryDecomposition_X4_hs_trace
-- name    : PositivityTheory.UnitaryDecomposition.X4.hs_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:33:40.122868+00:00
-- url     : https://prove2.me/theorems/e6ee33d0-c95a-50f8-a75d-4b187d50adee
-- title:
--   X4: hs trace
-- statement:
--   The X4 construction uses the hs trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/HsTrace.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/HsTrace.lean#L11-L16

import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_aa.hex_98.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_HsTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4

theorem PositivityTheory.UnitaryDecomposition.X4.hs_trace {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : (hs X : ℂ) = trace (Xᴴ * X) := by sorry
