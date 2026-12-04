-- Prove2me | Theorems.hex_dd.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_Gen_WQ_mul_div_cancel_of_eq
-- name    : PositivityTheory.SiegelWeilFormula.Gen.WQ.mul_div_cancel_of_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:02:56.205429+00:00
-- url     : https://prove2.me/theorems/ddba7b4a-1e8c-5c5c-b0e3-e23f397e7784
-- title:
--   WQ: mul div cancel of eq
-- statement:
--   The WQ construction uses the mul div cancel of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerEqualRank/MulDivCancelOfEq.lean#L16-L17

import Definitions.hex_07.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_LamTendsto
import Definitions.hex_77.hex_59.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerEqualRank_MulDivCancelOfEq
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
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter PositivityTheory.SiegelWeilFormula.Gen.W
open scoped TensorProduct Matrix Topology Classical

theorem PositivityTheory.SiegelWeilFormula.Gen.WQ.mul_div_cancel_of_eq (x y D : ℂ) (hD : D ≠ 0) (hy : y = D) : x * y / D = x := by sorry
