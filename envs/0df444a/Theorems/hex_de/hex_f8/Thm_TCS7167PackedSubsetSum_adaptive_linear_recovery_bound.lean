-- Prove2me | Theorems.hex_de.hex_f8.Thm_TCS7167PackedSubsetSum_adaptive_linear_recovery_bound
-- name    : TCS7167PackedSubsetSum.adaptive_linear_recovery_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:07:47.584713+00:00
-- url     : https://prove2.me/theorems/def85f85-aa91-55c7-9145-32d320ea2206
-- title:
--   Near-sharp recovery bound for adaptive modular measurements of public weights
-- statement:
--   In the published planted game, a randomized sampler factoring through q adaptive modular measurements of the weights has exact recovery probability at most (2^q+1)/2^n. At level k, an eventual n−k measurement budget implies negligible recovery. For n=q+h and m=q+s an unbounded decoder using q ordinary coordinate reads succeeds with probability at least (1−2^(−s))/2^h.
-- source:
--   Finite-group and adaptive-query analysis of the exact public Atlas game TCS7167PackedSubsetSum.planted_hard (608e80d0-7743-5aa9-9a7f-7b92361aad41). The matching construction uses the modular subset-sum collision argument, cf. Impagliazzo and Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, section 1.1, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf. The adaptive-query theorem is derived here.

import Definitions.hex_cf.hex_8d.Def_TCS7167_ModularQueries

open Atlas500.B TCS7167PackedSubsetSum TCS7167LinearObservations

theorem TCS7167PackedSubsetSum.adaptive_linear_recovery_bound :
  (∀ (S : Sampler Word Word) (N q : ℕ), UsesQueries S N q →
    recovery S N ≤ ((2:ℝ)^q + 1) / 2^items (level N)) ∧
  (∀ S : Sampler Word Word, (∃ K : ℕ, ∀ N ≥ K, UsesQueries S N (items (level N) - level N)) →
    negligible (recovery S)) ∧
  (∀ q h s : ℕ, ∃ (p : Policy (q+h) (q+s) q)
    (dec : R (q+s) → W q (q+s) → Cube (q+h)),
    (1-1/(2:ℝ)^s)/2^h ≤ avg (fun x : Cube (q+h) => avg (fun a : W (q+h) (q+s) =>
      indicator (dec (value a x) (p.trace a) = x)))) := by sorry
