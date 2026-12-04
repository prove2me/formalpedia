-- Prove2me | Theorems.hex_e7.hex_39.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_sand
-- name    : GlobalTheory.CompanionTheory.ColumnSplitting.sand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:03:26.256563+00:00
-- url     : https://prove2.me/theorems/e739fd31-6f5f-5461-be60-dadc7ffcec89
-- title:
--   Column Splitting: sand
-- statement:
--   The Column Splitting construction uses the sand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GramFrameIdentities.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GramFrameIdentities.lean#L20-L22

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_8d.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFrameIdentities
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting
variable {D : D7} {n t : ℕ} {B W : HSp D}

theorem GlobalTheory.CompanionTheory.ColumnSplitting.sand {k l a b c : ℕ} (G : Mx D k k) (x : Mx D k l) (u : Mx D l a) (y : Mx D k b) (v : Mx D b c) :
    adj (x ⬝ u) ⬝ (G ⬝ (y ⬝ v)) = adj u ⬝ ((adj x ⬝ (G ⬝ y)) ⬝ v) := by sorry
