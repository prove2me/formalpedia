-- Prove2me | Theorems.hex_ee.hex_d6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_smul_right
-- name    : GlobalTheory.CompanionTheory.RealMult.TorC.br_smul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:25.384442+00:00
-- url     : https://prove2.me/theorems/eed6ea47-7fa8-59d0-8b00-ce37ed42ed84
-- title:
--   Tor C: br smul right
-- statement:
--   The Tor C construction uses the br smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L31-L32

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_1c.hex_c0.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreApply
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.TorC
open CompanionTheory.D.LK (Pos)
variable {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RealMult.TorC.br_smul_right (r : ℂ) (x y : R) : br x (r • y) = r • br x y := by sorry
