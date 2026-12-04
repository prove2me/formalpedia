-- Prove2me | Theorems.hex_e3.hex_30.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_unrX_differentiable
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.unrX_differentiable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:56:18.363429+00:00
-- url     : https://prove2.me/theorems/e330959a-0837-55c7-a5f9-53e201776804
-- title:
--   WQ: unr X differentiable
-- statement:
--   The WQ construction uses the unr X differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/UnrXDifferentiable.lean#L14-L19

import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
import Definitions.hex_e0.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_UnrXDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.WQ
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped Topology Classical

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.unrX_differentiable (N M : ℕ) (c : ℂ) (q : ℕ) (hq : q ≠ 0) : Differentiable ℂ (unrX N M c q) := by sorry
