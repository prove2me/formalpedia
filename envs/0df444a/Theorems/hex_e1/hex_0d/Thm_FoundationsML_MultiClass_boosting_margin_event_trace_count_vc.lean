-- Prove2me | Theorems.hex_e1.hex_0d.Thm_FoundationsML_MultiClass_boosting_margin_event_trace_count_vc
-- name    : FoundationsML.MultiClass.boosting_margin_event_trace_count_vc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:28:09.500587+00:00
-- url     : https://prove2.me/theorems/e10d71ae-575a-5021-96de-2d2853957bf3
-- title:
--   Trace count of margin events of $N$-averages for a base class of VC-dimension $d$ (Schapire et al., proof of Thm 2)
-- statement:
--   This is the combinatorial step in the proof of Theorem 2 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, Section 2.2, p. 10). It bounds the number of distinct traces that the margin events of $N$-fold averages of base classifiers leave on a sample, when the base class has VC-dimension $d$.
--
--   **Setting.**
--
--   1. $\mathcal H$ is a class of binary classifiers $h:X\to\{-1,+1\}$ with VC-dimension $d\ge1$.
--   2. $\mathcal C_N$ is the set of unweighted averages $g=\frac1N\sum_{k=1}^Nh_k$ of $N\ge1$ base classifiers $h_1,\dots,h_N\in\mathcal H$ (repetitions allowed).
--   3. $x_1,\dots,x_m\in X$ are points and $y_1,\dots,y_m\in\{-1,+1\}$ are labels, with $m\ge d$.
--
--   **Statement.**
--
--   1. (Sauer's lemma.) The number of dichotomies of $\mathcal H$ on the points satisfies
--   $$
--   \big|\{(h(x_1),\dots,h(x_m)):h\in\mathcal H\}\big|\le\sum_{i=0}^d\binom mi\le\Big(\frac{em}d\Big)^d .
--   $$
--   2. The number of margin vectors of $\mathcal C_N$ satisfies
--   $$
--   \big|\{(y_1g(x_1),\dots,y_mg(x_m)):g\in\mathcal C_N\}\big|\le\Big(\frac{em}d\Big)^{dN}.
--   $$
--   3. For the class of events $\mathcal A=\{\{(x,y):yg(x)>\theta/2\}:g\in\mathcal C_N,\ \theta>0\}$ there is a family of at most
--   $$
--   (N+1)\Big(\frac{em}d\Big)^{dN}
--   $$
--   subsets of $\{1,\dots,m\}$ containing every trace $\{i:y_ig(x_i)>\theta/2\}$. In particular $s(\mathcal A,m)\le(N+1)(em/d)^{dN}$, where $s(\mathcal A,m)$ is the maximal number of distinct intersections of the events of $\mathcal A$ with an $m$-point sample.
--
--   This trace bound is what the uniform-convergence lemma (Devroye's refinement of the Vapnik–Chervonenkis inequality) consumes in the proof of Theorem 2, in place of the union bound over a finite base class used for Theorem 1. The factor $N+1$ reflects that $y\,g(x)$ takes values in the grid $\{-1,-1+2/N,\dots,1\}$, so only $N+1$ distinct thresholds $\theta$ matter.
--
--   **Formalization Note.** Base classifiers are Boolean functions $X\to\mathrm{Bool}$, read as $\pm1$ via $\mathrm{true}\mapsto1$, $\mathrm{false}\mapsto-1$. The VC-dimension uses the platform's `HasVCDim`, and an average is indexed by a tuple $v:\mathrm{Fin}\,N\to\mathcal H$. The sample is a tuple, and traces are recorded as subsets of indices, which can only increase the count compared with subsets of points.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 2.2, proof of Theorem 2, p. 10 (Sauer's lemma display, the bound |{<y_1 g(x_1),...,y_m g(x_m)> : g in C_N}| <= (em/d)^{dN}, and s(A,m) <= (N+1)(em/d)^{dN})

import Mathlib
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim

namespace FoundationsML.MultiClass

open FoundationsML.RademacherVC Finset in
theorem boosting_margin_event_trace_count_vc {X : Type*} (H : Set (X → Bool)) (d m N : ℕ)
    (hH : HasVCDim H d) (hd : 1 ≤ d) (hdm : d ≤ m) (hN : 0 < N)
    (x : Fin m → X) (y : Fin m → Bool) :
    (Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} : ℝ) ≤ (Real.exp 1 * m / d) ^ d ∧
    ((Set.range (fun v : Fin N → H => fun i => (if y i then 1 else -1 : ℝ) *
        ((1 / (N : ℝ)) * ∑ k, (if (v k : X → Bool) (x i) then 1 else -1)))).ncard : ℝ) ≤
      (Real.exp 1 * m / d) ^ (d * N) ∧
    ∃ 𝒜 : Finset (Finset (Fin m)), (𝒜.card : ℝ) ≤ (N + 1) * (Real.exp 1 * m / d) ^ (d * N) ∧
      ∀ (v : Fin N → H) (θ : ℝ), 0 < θ →
        univ.filter (fun i => θ / 2 < (if y i then 1 else -1 : ℝ) *
          ((1 / (N : ℝ)) * ∑ k, (if (v k : X → Bool) (x i) then 1 else -1))) ∈ 𝒜 := by sorry

end FoundationsML.MultiClass
