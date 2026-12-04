-- Prove2me | Theorems.hex_fb.hex_af.Thm_GlobalTheory_CompanionTheory_EisCovar_Transfer_blockMatrixTwoByTwoFin_transpose
-- name    : GlobalTheory.CompanionTheory.EisCovar.Transfer.blockMatrixTwoByTwoFin_transpose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:42:17.253485+00:00
-- url     : https://prove2.me/theorems/fbafe7f4-d20c-573c-9f64-3487e57e25e6
-- title:
--   Transfer: block Matrix Two By Two Fin transpose
-- statement:
--   The Transfer construction uses the block Matrix Two By Two Fin transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalGroupInductionGenerators.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalGroupInductionGenerators.lean#L23-L25

import Mathlib
import Definitions.hex_98.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixMul
import Definitions.hex_c1.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalGroupInductionGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCovar GlobalTheory.CompanionTheory.EisCovar.Transfer
variable {F₀ : Type} [Field F₀] {n : ℕ}

theorem GlobalTheory.CompanionTheory.EisCovar.Transfer.blockMatrixTwoByTwoFin_transpose {R : Type} (A B C E : Matrix (Fin n) (Fin n) R) :
    (blk4 A B C E)ᵀ = blk4 Aᵀ Cᵀ Bᵀ Eᵀ := by sorry
