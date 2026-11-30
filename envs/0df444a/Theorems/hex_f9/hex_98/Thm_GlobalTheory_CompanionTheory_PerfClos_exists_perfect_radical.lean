-- Prove2me | Theorems.hex_f9.hex_98.Thm_GlobalTheory_CompanionTheory_PerfClos_exists_perfect_radical
-- name    : GlobalTheory.CompanionTheory.PerfClos.exists_perfect_radical
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:29.363867+00:00
-- url     : https://prove2.me/theorems/f9983c0d-63e3-4738-aa11-48eb5794fc00
-- title:
--   Perf Clos: exists perfect radical
-- statement:
--   The Perf Clos construction uses the exists perfect radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPerfectRadical.lean#L5-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPerfectRadical.lean#L5-L48

import Mathlib
import Definitions.hex_ee.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPerfectRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfClos

theorem GlobalTheory.CompanionTheory.PerfClos.exists_perfect_radical (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] (I : Ideal S)
    (hp : (p : S) = 0) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), (p : T) = 0 ∧
      Function.Bijective (fun t : T => t ^ p) ∧
      (∀ t : T, ∃ (k : ℕ) (x : S), t ^ p ^ k = i x) ∧
      ∀ x : S, i x = 0 ↔ x ∈ I.radical := by sorry
