-- Prove2me | Theorems.hex_ef.hex_d9.Thm_GlobalTheory_CompanionTheory_ColSlice_continuous_colPr
-- name    : GlobalTheory.CompanionTheory.ColSlice.continuous_colPr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T03:24:42.789275+00:00
-- url     : https://prove2.me/theorems/efd9d97e-0ae1-56e2-9c79-97817caed653
-- title:
--   Col Slice: continuous col Pr
-- statement:
--   The Col Slice construction uses the continuous col Pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSchwartzRestrictionColumns.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSchwartzRestrictionColumns.lean#L29-L30

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d8.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzRestrictionColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColSlice
variable {D : D7} {n r t a : ℕ}

theorem GlobalTheory.CompanionTheory.ColSlice.continuous_colPr (hn : r + t = n) : Continuous (colPr (D := D) (a := a) hn) := by sorry
