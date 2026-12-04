-- Prove2me | Theorems.hex_ed.hex_d6.Thm_GlobalTheory_CompanionTheory_OneSurjC_up
-- name    : GlobalTheory.CompanionTheory.OneSurjC.up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:34:57.059227+00:00
-- url     : https://prove2.me/theorems/edd6a2c2-a979-5432-ba15-b9e8cd871d08
-- title:
--   One Surj C: up
-- statement:
--   The One Surj C construction uses the up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L136-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L136-L146

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}

theorem GlobalTheory.CompanionTheory.OneSurjC.up (a : ℕ) (hex : ∀ s, a < s → ∀ p (y : K.X p s), K.dv p s y = 0 → y ∈ (K.col p).B s) {n : ℕ} (k : ℕ)
    {x : ∀ p q, K.X p q} (hx : x ∈ K.T n) (hD : K.D x = 0) (hs : Vn K (a + 1 + k) x) :
    ∃ x' w, x' ∈ K.T n ∧ K.D x' = 0 ∧ Vn K (a + 1) x' ∧ Pv K n w ∧ x - x' = K.D w := by sorry
