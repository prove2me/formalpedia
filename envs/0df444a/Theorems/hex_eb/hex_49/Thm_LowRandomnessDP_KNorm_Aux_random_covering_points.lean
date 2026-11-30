-- Prove2me | Theorems.hex_eb.hex_49.Thm_LowRandomnessDP_KNorm_Aux_random_covering_points
-- name    : LowRandomnessDP.KNorm.Aux.random_covering_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:52.803687+00:00
-- url     : https://prove2.me/theorems/eb492275-8644-4500-b230-4e683b8e3051
-- title:
--   Existence of a covering, locally sparse point set for a John-normalized body
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $d\ge1$ and let $K\subseteq\mathbb R^d$ be an admissible body (compact, convex, symmetric, absorbing) with $B_2^d(1)\subseteq K\subseteq B_2^d(\sqrt d)$. Then there are a countable set $S\subseteq\mathbb R^d$ and integers $k(1),\dots,k(d)$ such that
--
--   1. every $v\in\mathbb R^d$ lies within $\|\cdot\|_K$-distance $1$ of some point of $S$;
--   2. for every $\ell\in\{1,\dots,d\}$ we have $1\le k(\ell)\le C\,d\log(d+1)\,e^{d/\ell}$, and every closed $\|\cdot\|_K$-ball of radius $1+1/\ell$ contains at most $k(\ell)$ points of $S$.
--
--   This is the probabilistic-method core of the proof of Lemma 3.1: $S$ is the periodic extension of $s=\lceil\lambda\operatorname{vol}(T)/\operatorname{vol}(K)\rceil$ independent uniform points of the flat torus $T=\mathbb R^d/(L\mathbb Z^d)$ with $\lambda=\Theta(d\log(d+1))$; covering and secludedness hold simultaneously for some realization.
-- source:
--   Ghentiyala–Kamath–Kumar–Manurangsi, Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries, STOC 2027 submission #514, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf, §3.1 proof of Lemma 3.1 (PDF p. 9–10): existence of a covering and secluded random point set S (the probabilistic-method part)

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LowRandomnessDP.KNorm.Aux

theorem random_covering_points :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 0 < d → ∀ K : Set (Vec d), IsBody K →
      euclideanBall d 1 ⊆ K → K ⊆ euclideanBall d (Real.sqrt d) →
      ∃ (S : Set (Vec d)) (k : ℕ → ℕ), S.Countable ∧
        (∀ v, ∃ s ∈ S, kNorm K (v - s) ≤ 1) ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → 0 < k ℓ ∧
          (k ℓ : ℝ) ≤ C * d * Real.log (d + 1) * Real.exp ((d : ℝ) / ℓ) ∧
          ∀ v, CountLe {s ∈ S | kNorm K (s - v) ≤ 1 + 1 / (ℓ : ℝ)} (k ℓ) := by sorry

end LowRandomnessDP.KNorm.Aux
