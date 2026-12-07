-- Prove2me | Theorems.hex_de.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_CellDecomp_mat_mul__9aa8a1201695
-- name    : P2M_GlobalTheory_CompanionTheory_CellDecomp_mat_mul__9aa8a1201695
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:04.409382+00:00
-- url     : https://prove2.me/theorems/de3c6d51-b541-5778-bf6b-2abf4903d341
-- title:
--   P2 M Global Theory Companion Theory Cell Decomp mat mul  9aa8a1201695: P2 M Global Theory Companion Theory Cell Decomp mat mul  9aa8a1201695
-- statement:
--   The P2 M Global Theory Companion Theory Cell Decomp mat mul  9aa8a1201695 construction uses the P2 M Global Theory Companion Theory Cell Decomp mat mul  9aa8a1201695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L204-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PtMMapOfZero.lean#L204-L204

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_30.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PtMMapOfZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellDecomp
variable {D : D7} {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_CellDecomp_mat_mul__9aa8a1201695 (x y : G D n) : mat (x * y) = mat x * mat y := by sorry

alias «GlobalTheory».«CompanionTheory».«CellDecomp».«mat_mul'» := P2M_GlobalTheory_CompanionTheory_CellDecomp_mat_mul__9aa8a1201695
