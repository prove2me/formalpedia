-- Prove2me | Theorems.hex_e8.hex_d8.Thm_P2M_PositivityTheory_UnitaryDecomposition_X4_hs_inv__42ba1f14af68
-- name    : P2M_PositivityTheory_UnitaryDecomposition_X4_hs_inv__42ba1f14af68
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:46.565634+00:00
-- url     : https://prove2.me/theorems/e8d847b6-6f48-5efa-b9d3-d544b538cc89
-- title:
--   P2 M Positivity Theory Unitary Decomposition X4 hs inv  42ba1f14af68: P2 M Positivity Theory Unitary Decomposition X4 hs inv  42ba1f14af68
-- statement:
--   The P2 M Positivity Theory Unitary Decomposition X4 hs inv  42ba1f14af68 construction uses the P2 M Positivity Theory Unitary Decomposition X4 hs inv  42ba1f14af68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L27-L33

import Definitions.hex_64.hex_14.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Unfold
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_79.hex_e2.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IsFdAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4

theorem P2M_PositivityTheory_UnitaryDecomposition_X4_hs_inv__42ba1f14af68 {m : ℕ} {ε : Fin m → Bool} (g : UJ ε) : hs (umat g⁻¹) = hs (umat g) := by sorry

alias «PositivityTheory».«UnitaryDecomposition».«X4».«hs_inv'» := P2M_PositivityTheory_UnitaryDecomposition_X4_hs_inv__42ba1f14af68
