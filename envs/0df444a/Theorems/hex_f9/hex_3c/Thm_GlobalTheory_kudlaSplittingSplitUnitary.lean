-- Prove2me | Theorems.hex_f9.hex_3c.Thm_GlobalTheory_kudlaSplittingSplitUnitary
-- name    : GlobalTheory.kudlaSplittingSplitUnitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:04:50.634685+00:00
-- url     : https://prove2.me/theorems/f93c87cc-1810-525e-9201-1866724c85f2
-- title:
--   Global Theory: kudla Splitting Split Unitary
-- statement:
--   The Global Theory construction uses the kudla Splitting Split Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KudlaSplittingSplitUnitary.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KudlaSplittingSplitUnitary.lean#L17-L42

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_52.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationSplitUnitarySchwartzBruhStatement
import Definitions.hex_a5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationIntertwinesHeisenbergStatement
import Definitions.hex_89.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesL2SpaceStatement
import Definitions.hex_64.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryWeilRepresentationIsSmoothStatement
import Definitions.hex_55.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharacterAbsScalarBasicPropertiesStatement
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadExtTopologyStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KudlaSplittingSplitUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
open GlobalTheory

theorem GlobalTheory.kudlaSplittingSplitUnitary : GlobalTheory.Published.KudlaSplittingSplitUnitary := by sorry
