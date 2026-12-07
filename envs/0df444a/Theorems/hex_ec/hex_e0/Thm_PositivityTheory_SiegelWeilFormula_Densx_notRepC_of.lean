-- Prove2me | Theorems.hex_ec.hex_e0.Thm_PositivityTheory_SiegelWeilFormula_Densx_notRepC_of
-- name    : PositivityTheory.SiegelWeilFormula.Densx.notRepC_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:06.065707+00:00
-- url     : https://prove2.me/theorems/ece0e3e0-ded8-51e5-8c45-f52bfd48c3df
-- title:
--   Densx: not Rep C of
-- statement:
--   The Densx construction uses the not Rep C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/NotRep.lean#L26-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/NotRep.lean#L26-L83

import Definitions.hex_1c.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_Pieces
import Definitions.hex_8e.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
import Definitions.hex_a7.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_NotRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.SW
open scoped TensorProduct ENNReal NNReal

theorem PositivityTheory.SiegelWeilFormula.Densx.notRepC_of (hE1 : PositivityTheory.PfSWUS.HMass.OneVecBinary) (hM : MassCAll) : NotRepC := by sorry
