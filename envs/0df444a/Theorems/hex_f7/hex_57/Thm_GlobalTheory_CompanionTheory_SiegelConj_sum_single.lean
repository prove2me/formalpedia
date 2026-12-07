-- Prove2me | Theorems.hex_f7.hex_57.Thm_GlobalTheory_CompanionTheory_SiegelConj_sum_single
-- name    : GlobalTheory.CompanionTheory.SiegelConj.sum_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:24:34.004924+00:00
-- url     : https://prove2.me/theorems/f7578ae9-c7e1-58c5-bc3d-293e75524a2c
-- title:
--   Siegel Conj: sum single
-- statement:
--   The Siegel Conj construction uses the sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L35-L44

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
variable {R : Type} [CommRing R] {n r : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelConj.sum_single (r : ℕ) : ∑ i : Fin r, (Matrix.single i i 1 : Matrix (Fin r) (Fin r) R) = 1 := by sorry
