-- Prove2me | Theorems.hex_eb.hex_3a.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_creq_annq_topq_same
-- name    : GlobalTheory.CompanionTheory.PairMult.TopK.creq_annq_topq_same
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:16.892757+00:00
-- url     : https://prove2.me/theorems/eb3ae852-559c-53b4-b0af-6939607b25ba
-- title:
--   Top K: creq annq topq same
-- statement:
--   The Top K construction uses the creq annq topq same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CreqAnnqTopqSame.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CreqAnnqTopqSame.lean#L78-L85

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
open GlobalTheory.CompanionTheory.PairMult
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.TopK
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.TopK.creq_annq_topq_same {lev : Fin n → ℕ} {l : Lt n} (x : V) (h : l ∈ omQ lev) :
    creq l (annq l (topq lev x)) = topq lev x := by sorry
