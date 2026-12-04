-- Prove2me | Theorems.hex_fd.hex_03.Thm_GlobalTheory_CompanionTheory_EisCellsAsm_eisCells_of
-- name    : GlobalTheory.CompanionTheory.EisCellsAsm.eisCells_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:46:46.571118+00:00
-- url     : https://prove2.me/theorems/fd0376e9-9e9d-5ee6-af33-016eb90a1f4c
-- title:
--   Eis Cells Asm: eis Cells of
-- statement:
--   The Eis Cells Asm construction uses the eis Cells of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCellsDecomposition.lean#L86-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCellsDecomposition.lean#L86-L142

import Definitions.hex_f2.hex_cd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_Unfold2
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCellsAsm
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.EisCellsAsm.eisCells_of : Bruhat → RatPts → PInv → Term2 → EisCells := by sorry
