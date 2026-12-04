-- Prove2me | Theorems.hex_ff.hex_fd.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFock_loc_add__e70dd8f92efc
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFock_loc_add__e70dd8f92efc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:21:20.770518+00:00
-- url     : https://prove2.me/theorems/fffd0f3c-b76f-59d8-8c5a-8f5cd0895cbf
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFock loc add  e70dd8f92efc: P2 M Positivity Theory Siegel Weil Formula KFock loc add  e70dd8f92efc
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFock loc add  e70dd8f92efc construction uses the P2 M Positivity Theory Siegel Weil Formula KFock loc add  e70dd8f92efc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockSpaces/ContinuousLoc.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockSpaces/ContinuousLoc.lean#L47-L50

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_ea.hex_44.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_VolumeIsAddHaar
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Definitions.hex_5e.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockSpaces_ContinuousLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFock
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ) (R : RD d) (w : InfinitePlace F)

theorem P2M_PositivityTheory_SiegelWeilFormula_KFock_loc_add__e70dd8f92efc (X Z : Mx F E d.m d.n) : R.loc w (X + Z) = R.loc w X + R.loc w Z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFock».«loc_add'» := P2M_PositivityTheory_SiegelWeilFormula_KFock_loc_add__e70dd8f92efc
