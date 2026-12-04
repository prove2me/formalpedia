-- Prove2me | Theorems.hex_e1.hex_b2.Thm_P2M_PositivityTheory_SiegelWeilFormula_Atop_iteratedDeriv_const_mul__fca2e7f4709c
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Atop_iteratedDeriv_const_mul__fca2e7f4709c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:31:37.84742+00:00
-- url     : https://prove2.me/theorems/e1b2c2d3-55f1-561e-84cd-4876ab80db94
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Atop iterated Deriv const mul  fca2e7f4709c: P2 M Positivity Theory Siegel Weil Formula Atop iterated Deriv const mul  fca2e7f4709c
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Atop iterated Deriv const mul  fca2e7f4709c construction uses the P2 M Positivity Theory Siegel Weil Formula Atop iterated Deriv const mul  fca2e7f4709c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockVacuumBounds/MainEq.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockVacuumBounds/MainEq.lean#L14-L20

import Definitions.hex_72.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSchwartzSums_HolValueAtFinsum
import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_1e.hex_b9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_MainEq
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Atop
open PositivityTheory.SiegelWeilFormula.KMain

theorem P2M_PositivityTheory_SiegelWeilFormula_Atop_iteratedDeriv_const_mul__fca2e7f4709c (c : ℂ) (r : ℕ) : ∀ f : ℂ → ℂ,
    iteratedDeriv r (fun z => c * f z) = fun z => c * iteratedDeriv r f z := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Atop».«iteratedDeriv_const_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Atop_iteratedDeriv_const_mul__fca2e7f4709c
