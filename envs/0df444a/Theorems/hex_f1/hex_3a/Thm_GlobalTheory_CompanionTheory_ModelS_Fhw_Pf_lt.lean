-- Prove2me | Theorems.hex_f1.hex_3a.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Pf_lt
-- name    : GlobalTheory.CompanionTheory.ModelS.Fhw.Pf_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:00:56.517059+00:00
-- url     : https://prove2.me/theorems/f13a1583-c942-5b5d-b1a7-5c74a4f5e418
-- title:
--   Fhw: Pf lt
-- statement:
--   The Fhw construction uses the Pf lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionKHighestWeight.lean#L292-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionKHighestWeight.lean#L292-L302

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Fhw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.Fhw.Pf_lt {d : Fin n → ℤ} (hd : ∀ j : Fin n, (j : ℕ) + 1 < n → 0 ≤ d j) {g : Mat n} (hg : g ∈ GLs n)
    {a b : Fin n} (hab : a < b) : fderiv ℂ (Pf d) g (g * Matrix.single a b 1) = 0 := by sorry
