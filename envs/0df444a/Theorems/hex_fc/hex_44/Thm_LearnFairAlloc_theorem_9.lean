-- Prove2me | Theorems.hex_fc.hex_44.Thm_LearnFairAlloc_theorem_9
-- name    : LearnFairAlloc.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:33.400739+00:00
-- url     : https://prove2.me/theorems/fc4466c3-b3b5-5210-b720-46bb97b0e184
-- title:
--   Theorem 9 — Algorithm 6 never gets stuck and makes O(n m^6) proposals
-- statement:
--   There is an absolute constant $C$ such that the following holds for all $n\ge1$ agents, all $m\ge1$ goods ordered $0,\dots,m-1$ and all monotone goods valuations. Algorithm 6 may be run with any admissible choices and against any adversary that returns witnesses of EF1 violation.
--
--   (a) It never gets stuck. Before the first proposal, and after every partial run whose last proposal received a witness of EF1 violation, there is an admissible next proposal: an almost-contiguous allocation consistent with the current blacklist.
--
--   (b) Every partial run has at most $C\cdot n\cdot m^6$ proposals.
--
--   (c) Every terminal run ends at an almost-contiguous EF1 allocation.
--
--   Since the algorithm stops exactly when a proposal is certified EF1 and every proposal is almost-contiguous, every run stops after at most $C n m^6$ proposals at an almost-contiguous EF1 allocation.
--
--   Differences from the source:
--   - reading: "at most $O(nm^6)$ proposals" → there is an absolute $C\in\mathbb N$ with at most $C n m^6$ proposals for all $n\ge1$, $m\ge1$, all monotone goods valuations, all adversaries and all admissible choices; reason: the standard reading of $O(\cdot)$; $m=0$ is excluded as a boundary convention of the asymptotic bound, since a run then has one proposal while $C n\,0^6=0$.
--   - encoding: "terminates … and outputs an almost-contiguous EF1 allocation" → (a) existence of an admissible next proposal after every witness, (b) a bound on every partial run, and (c) an explicit almost-contiguous EF1 conclusion for terminal runs; reason: terminality is defined without assuming EF1, so the three clauses state progress, bounded termination and the paper's output conclusion.
--   - encoding: agents $[n]$ and goods ordered $1,\dots,m$ → `Fin n` and `Fin m` in natural order; reason: Lean convention; same instances.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Theorem 9, p. 38 (PDF 39); Algorithm 6, p. 39 (PDF 40)

import Mathlib
import Definitions.hex_13.hex_b4.Def_LearnFairAlloc_Feedback

namespace LearnFairAlloc

/-- Theorem 9 (arXiv:2606.31457v3, p. 38, PDF 39): there is an absolute constant `C` such that, for
all `n ≥ 1` agents, `m ≥ 1` goods and monotone goods valuations, Algorithm 6 run against any
adversary with any admissible choices
(a) never gets stuck: after any partial run whose last proposal received a witness of EF1
    violation (or before the first proposal), an admissible next proposal exists; and
(b) makes at most `C · n · m^6` proposals.
(c) every terminal run ends at a proposal certified EF1, which is almost-contiguous.
Hence every run stops after at most `C · n · m^6` proposals at an almost-contiguous EF1
allocation. -/
theorem theorem_9 :
    ∃ C : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∀ v : Fin n → Finset (Fin m) → ℝ, (∀ i, IsMonotoneGoodsValuation (v i)) →
        (∀ (L : ℕ) (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n),
            IsAlg6PartialRun v L A w →
            (0 < L → EF1Envies v (A (L - 1)) (w (L - 1)).1 (w (L - 1)).2) →
            ∃ A' : Fin n → Finset (Fin m), IsAdmissible A' (blacklistBefore A w L)) ∧
        (∀ (L : ℕ) (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n),
            IsAlg6PartialRun v L A w → L ≤ C * n * m ^ 6) ∧
        (∀ (L : ℕ) (A : ℕ → Fin n → Finset (Fin m)) (w : ℕ → Fin n × Fin n),
            IsAlg6TerminalRun v L A w →
              IsAlmostContiguous (A (L - 1)) ∧ IsEF1 v (A (L - 1))) := by sorry

end LearnFairAlloc
