-- Prove2me | Theorems.hex_dc.hex_d9.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_iwaQ_of__285ed99ba258
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Avac_iwaQ_of__285ed99ba258
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:52:26.685246+00:00
-- url     : https://prove2.me/theorems/dcd9928a-130c-5530-b10c-8a99c0b71d51
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Avac iwa Q of  285ed99ba258: P2 M Positivity Theory Siegel Weil Formula Avac iwa Q of  285ed99ba258
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Avac iwa Q of  285ed99ba258 construction uses the P2 M Positivity Theory Siegel Weil Formula Avac iwa Q of  285ed99ba258 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IwaTop.lean#L17-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/IwaTop.lean#L17-L46

import Definitions.hex_b5.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_SubMulRight
import Definitions.hex_19.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaLine
import Definitions.hex_e3.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaEps
import Definitions.hex_0f.hex_d9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling (absE)

theorem P2M_PositivityTheory_SiegelWeilFormula_Avac_iwaQ_of__285ed99ba258 (hT : TAll) : IwaQ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Avac».«iwaQ_of'» := P2M_PositivityTheory_SiegelWeilFormula_Avac_iwaQ_of__285ed99ba258
