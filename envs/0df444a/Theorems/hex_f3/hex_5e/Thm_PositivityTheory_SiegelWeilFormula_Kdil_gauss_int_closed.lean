-- Prove2me | Theorems.hex_f3.hex_5e.Thm_PositivityTheory_SiegelWeilFormula_Kdil_gauss_int_closed
-- name    : PositivityTheory.SiegelWeilFormula.Kdil.gauss_int_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:05.03388+00:00
-- url     : https://prove2.me/theorems/f35e3cc4-5564-55c5-8cca-3ecd3f44645c
-- title:
--   Kdil: gauss int closed
-- statement:
--   The Kdil construction uses the gauss int closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/LocGaussPf.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/LocGaussPf.lean#L35-L35

import Definitions.hex_da.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Imports
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Definitions.hex_37.hex_64.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocGaussPf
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

theorem PositivityTheory.SiegelWeilFormula.Kdil.gauss_int_closed : type_of% @gauss_int_pf := by sorry
