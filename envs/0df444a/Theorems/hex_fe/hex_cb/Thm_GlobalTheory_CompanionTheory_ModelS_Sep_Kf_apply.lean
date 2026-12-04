-- Prove2me | Theorems.hex_fe.hex_cb.Thm_GlobalTheory_CompanionTheory_ModelS_Sep_Kf_apply
-- name    : GlobalTheory.CompanionTheory.ModelS.Sep.Kf_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:23:05.580581+00:00
-- url     : https://prove2.me/theorems/fecb4511-04e3-5673-83df-76c9773e4a40
-- title:
--   Sep: Kf apply
-- statement:
--   The Sep construction uses the Kf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOnUnitaryOfVanishAtOne.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOnUnitaryOfVanishAtOne.lean#L69-L76

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_30.hex_49.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_Imports
import Definitions.hex_ae.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOnUnitaryOfVanishAtOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Sep
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.Sep.Kf_apply (a b : Fin n) (h : GlobalTheory.CompanionTheory.ModelS.SmF n) {g : Mat n} (hg : g ∈ GLs n) :
    (GlobalTheory.CompanionTheory.ModelS.Kf a b h).1 g = (1 / 2 : ℂ) * (Rd (Matrix.single a b 1) h.1 g - Complex.I * Rd (Matrix.single a b Complex.I) h.1 g)
      - (1 / 2 : ℂ) * (Rd (Matrix.single b a 1) h.1 g + Complex.I * Rd (Matrix.single b a Complex.I) h.1 g) := by sorry
