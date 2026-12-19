-- Prove2me | Theorems.hex_ff.hex_81.Thm_HotellingEq_claim_14
-- name    : HotellingEq.claim_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:26.634212+00:00
-- url     : https://prove2.me/theorems/ff81b034-84f1-5ffa-bea4-1e1d424b6a1d
-- title:
--   Claim 14 (proof of Claim 7) — bit(t − 1) misses [x − ϵ, x)
-- statement:
--   At iteration t of the while loop of Algorithm 1 (with k ≠ Null, so x and ϵ = 2^{−t} are defined), bit(t − 1) ∩ [x − ϵ, x) = ∅.
--
--   Differences from the source:
--   - reading: Section 3 instance I = (Pv, m, F, R) with Pv ⊆ Z+ and F : Pv → Z+ → IntInstance: R ≥ 1 an integer, Pv ⊆ {0, …, R} nonempty, F(p) ≥ 1 for p ∈ Pv; voter measure Σ_p F(p)·δ_p; reason: Z+ read as the nonnegative integers (Appendix D.3, PDF 34; Example 3.1 has a candidate at 0); Pv is the support of the voters, so F ≥ 1 on it
--   - reading: §1.3 and footnote 3: for continuous Pc, deviations keep |s′ − sj| ≥ δ → δ = 0 in Section 3: profiles are distinct points of [0, R] and deviations go to any point of [0, R] \ S (Pc = Icc 0 R); reason: the formal Section 3 instance (PDF 8) says only "distinct points in [0, R]" and its proofs move candidates by arbitrarily small amounts (Claim 8 moves to (x + si)/2)
--   - encoding: Algorithms 1 and 2 as printed, and "iteration t" / "iteration of Algorithm 2" → explicit state machines a1After / a1Pass / a2Trace / a2Step on s : ℕ → ℝ (candidate j at s j); iterations are indexed by the number of completed passes; reason: statements about runs of the algorithms need the algorithms as objects
--   - reading: ambiguities of Algorithms 1-2 (PDF 11-12) → min{y ∈ bit(i−1) | y > s} = nextBit (i−1) s; line 7 requires k < m; line 8 sets s_{k+1} then s_k; i increments after every pass; Null = empty max; B2 of an index > m is ∅; z in both sets takes line 10; s_0 = −∞ at line 5; at most m + 1 iterations of Algorithm 2; reason: the only readings under which the printed lines are defined; declared in the definition module
--   - encoding: "is a PNE" for the configuration of a run → IsSortedPNE: s1 < ⋯ < sm in [0, R] and the set {s1, …, sm} is a PNE; reason: a configuration of the algorithms is a profile of m distinct ordered points
--   - reading: "Consider the iteration t" (x, ϵ defined) → hypothesis k ≠ Null at iteration t; reason: x and ϵ exist only when line 6 is reached
-- source:
--   arXiv:2412.12523v2, Claim 14 (proof of Claim 7), p. 28

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-- Claim 14 (proof of Claim 7, PDF p. 28): at iteration `t` of Algorithm 1 (with `k ≠ Null`), `bit(t − 1) ∩ [x − ϵ, x) = ∅`. -/
theorem claim_14 (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 (t - 1)).s)
    (hnh : (a1After I.Pv I.R m s0 (t - 1)).halted = false)
    (k : ℕ) (hk : firstOutside I.R (t - 1) m S = some k) :
    bit I.R (t - 1) ∩ Set.Ico (nextBit (t - 1) (S k) - epsOf t) (nextBit (t - 1) (S k)) = ∅ := by sorry

end HotellingEq
