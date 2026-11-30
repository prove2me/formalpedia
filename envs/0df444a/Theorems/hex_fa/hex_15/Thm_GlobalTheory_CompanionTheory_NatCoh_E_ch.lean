-- Prove2me | Theorems.hex_fa.hex_15.Thm_GlobalTheory_CompanionTheory_NatCoh_E_ch
-- name    : GlobalTheory.CompanionTheory.NatCoh.E_ch
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:43.201014+00:00
-- url     : https://prove2.me/theorems/fa156c52-ede9-53de-9dc4-a467315355dd
-- title:
--   Nat Coh: E ch
-- statement:
--   The Nat Coh construction uses the E ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L103-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CochainDegreeZeroSubsingleton.lean#L103-L134

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh

theorem GlobalTheory.CompanionTheory.NatCoh.E_ch {n : ℕ} (b : ℕ) (c : Fin (n + 1) → ℕ) (hc : Monotone c) :
    E b (ch c hc) = ch (sn c (c (Fin.last n) + b)) (sn_mono hc (Nat.le_add_right _ _)) := by sorry
