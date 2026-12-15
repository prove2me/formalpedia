-- Prove2me | Theorems.hex_eb.hex_bc.Thm_KarpovKarabekyan2026_gcd_dvd_of_attainable
-- name    : KarpovKarabekyan2026.gcd_dvd_of_attainable
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:12:45.962531+00:00
-- url     : https://prove2.me/theorems/ebbc3c6b-635a-538e-9127-83b568191080
-- title:
--   Corollary 1, necessity: gcd(L) divides nS for every attainable L
-- statement:
--   If L is the pattern of a profile of n ballots, then gcd(L) divides n m(m+1)/2, m = L.sum.
-- source:
--   A. Karpov and D. Karabekyan, A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule, arXiv:2612.15764 (2026), Proof of Corollary 1

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib

namespace KarpovKarabekyan2026

open Finset

theorem gcd_dvd_of_attainable {n : ℕ} {L : List ℕ} (h : Attainable n L) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  sorry

end KarpovKarabekyan2026
