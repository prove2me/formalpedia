-- Prove2me | Theorems.hex_f2.hex_f2.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_diff
-- name    : GlobalTheory.CompanionTheory.LTPer.LogConv.near_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:27.178201+00:00
-- url     : https://prove2.me/theorems/f2f256a3-a205-58bd-a38c-0cae1d8ef049
-- title:
--   Log Conv: near diff
-- statement:
--   The Log Conv construction uses the near diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateScaledIterateTends.lean#L154-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateScaledIterateTends.lean#L154-L169

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}

theorem GlobalTheory.CompanionTheory.LTPer.LogConv.near_diff (E : PerEnv S F ϖ) {ϖ' : B} (hu : ϖ * ϖ' = 1) {q : ℕ} (hq : 2 ≤ q) {Q : B}
    {k n0 : ℕ} (h : Near S ϖ (F k) 1 (ltIter ϖ q n0 Q)) (j : ℕ) :
    Near S ϖ (F k) (1 + j) (ϖ ^ n0 * (ϖ' ^ (n0 + j + 1) * ltIter ϖ q (n0 + j + 1) Q -
      ϖ' ^ (n0 + j) * ltIter ϖ q (n0 + j) Q)) := by sorry
