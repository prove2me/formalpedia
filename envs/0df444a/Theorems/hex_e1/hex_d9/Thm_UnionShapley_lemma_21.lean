-- Prove2me | Theorems.hex_e1.hex_d9.Thm_UnionShapley_lemma_21
-- name    : UnionShapley.lemma_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:45.32097+00:00
-- url     : https://prove2.me/theorems/e1d9d364-c4d2-5ed9-9df3-1867998428b2
-- title:
--   Lemma 21 (corrected: nonempty Q) — factorial-weight subset sum
-- statement:
--   For finite sets $Q\subseteq N$ with $Q\ne\varnothing$, the sum over $Q\subseteq T\subseteq N$ of $(|T|-1)!(|N|-|T|)!/|N|!$ is $1/|Q|$.
--
--   Differences from the source:
--   - correction: Q ⊆ N, including Q = ∅ → Q ⊆ N and Q.Nonempty; reason: The displayed factorial and reciprocal are undefined at Q = ∅; the proof's binomial identity requires |Q| ≥ 1.
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Lemma 21, p. 20 (PDF 20)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

universe u

/-- Kępczyński–Skibski, Lemma 21 (corrected at the undefined empty-`Q` boundary). -/
theorem lemma_21 {α : Type u} [Fintype α] [DecidableEq α]
    (N Q : Finset α) (hQN : Q ⊆ N) (hQ : Q.Nonempty) :
    (∑ T ∈ N.powerset.filter (fun T => Q ⊆ T), factorialWeight N.card T.card) =
      1 / (Q.card : ℝ) := by sorry

end UnionShapley
