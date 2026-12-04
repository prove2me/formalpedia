-- Prove2me | Theorems.hex_f4.hex_c4.Thm_GlobalTheory_CompanionTheory_LefPair_tw_eq
-- name    : GlobalTheory.CompanionTheory.LefPair.tw_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:38:59.322422+00:00
-- url     : https://prove2.me/theorems/f4c40126-0f9c-5cff-b2d3-90c2428b5ccf
-- title:
--   Lef Pair: tw eq
-- statement:
--   The Lef Pair construction uses the tw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean#L16-L20

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_9b.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
import Theorems.hex_8b.hex_05.Thm_GlobalTheory_LocLanglands_Laws_tw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open GlobalTheory.BCT Formalism.BasicNotions
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LefPair
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ)

theorem GlobalTheory.CompanionTheory.LefPair.tw_eq (x d : GL (Fin n) ℂ) : PositivityTheory.RgTw.tw x d = twConj (θ n) x d := by sorry
