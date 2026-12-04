-- Prove2me | Theorems.hex_e9.hex_27.Thm_P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_mul_const__ccf8b839917b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_mul_const__ccf8b839917b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:19:42.120086+00:00
-- url     : https://prove2.me/theorems/e9271d35-d4ab-54b2-894e-bf9e97421c90
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv mul const  ccf8b839917b: P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv mul const  ccf8b839917b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv mul const  ccf8b839917b construction uses the P2 M Positivity Theory Siegel Weil Formula Kdil iterated Deriv mul const  ccf8b839917b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/Assembly.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/Assembly.lean#L12-L20

import Definitions.hex_d1.hex_29.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_FirstCountableGR
import Definitions.hex_8c.hex_57.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Assembly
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
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil

theorem P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_mul_const__ccf8b839917b (f : ℂ → ℂ) (c : ℂ) :
    ∀ r : ℕ, iteratedDeriv r (fun z => f z * c) = fun z => iteratedDeriv r f z * c := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Kdil».«iteratedDeriv_mul_const'» := P2M_PositivityTheory_SiegelWeilFormula_Kdil_iteratedDeriv_mul_const__ccf8b839917b
