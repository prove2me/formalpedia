-- Prove2me | Theorems.hex_e3.hex_13.Thm_PositivityTheory_SiegelWeilFormula_Act_secUnf_of_cLaw
-- name    : PositivityTheory.SiegelWeilFormula.Act.secUnf_of_cLaw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:01:12.420526+00:00
-- url     : https://prove2.me/theorems/e31317e5-d18f-566b-b7bc-719b09d2b026
-- title:
--   Act: sec Unf of c Law
-- statement:
--   The Act construction uses the sec Unf of c Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/SecUnfOfCLaw.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/SecUnfOfCLaw.lean#L13-L21

import Definitions.hex_f5.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ImportsAlt
import Definitions.hex_10.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContSingle
import Definitions.hex_a8.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ParabolicUnipotents
import Definitions.hex_5a.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SecUnfOfCLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act

theorem PositivityTheory.SiegelWeilFormula.Act.secUnf_of_cLaw : AbsConv → CLawEx → SecUnf := by sorry
