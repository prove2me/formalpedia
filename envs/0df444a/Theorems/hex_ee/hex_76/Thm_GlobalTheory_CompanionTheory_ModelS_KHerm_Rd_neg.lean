-- Prove2me | Theorems.hex_ee.hex_76.Thm_GlobalTheory_CompanionTheory_ModelS_KHerm_Rd_neg
-- name    : GlobalTheory.CompanionTheory.ModelS.KHerm.Rd_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:23:38.836615+00:00
-- url     : https://prove2.me/theorems/ee76978e-efaa-5c6b-b7c7-04345c8d0b93
-- title:
--   KHerm: Rd neg
-- statement:
--   The KHerm construction uses the Rd neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KActionSkewAdjointL2.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KActionSkewAdjointL2.lean#L42-L43

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_91.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KActionSkewAdjointL2
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_21.hex_53.Thm_GlobalTheory_Dec_FormF_Rd_neg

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.KHerm
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.KHerm.Rd_neg (X : Mat n) (f : Mat n → ℂ) (g : Mat n) : Rd (-X) f g = -Rd X f g := by sorry
