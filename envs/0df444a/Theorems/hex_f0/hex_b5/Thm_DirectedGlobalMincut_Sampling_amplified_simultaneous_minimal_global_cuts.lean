-- Prove2me | Theorems.hex_f0.hex_b5.Thm_DirectedGlobalMincut_Sampling_amplified_simultaneous_minimal_global_cuts
-- name    : DirectedGlobalMincut.Sampling.amplified_simultaneous_minimal_global_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:33:18.064409+00:00
-- url     : https://prove2.me/theorems/f0b59a47-db6e-503a-be37-0951ce9970b3
-- title:
--   $R$ samples: all fail on some minimal global min cut $\not\ni r$ w.p. $\le 2^{-R}$
-- statement:
--   Independent repetition for global cuts: among $R$ samples, some arborescence 1-respects all minimal global minimum cuts avoiding $r$, except with probability $2^{-R}$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative weights $w$ and a vertex $r$. Let $\kappa$ be a marginal contraction kernel for $q$ on spanning $r$-arborescences, with $q(\delta^-(S))\le1$ for every global minimum cut $S$. Let $\mu_t$ be the law of the arborescence after $t$ rounds from $T_0$, where $2n^2\le2^t$. Draw $T^{(1)},\dots,T^{(R)}$ independently from $\mu_t$. Then
--   $$\Pr\Bigl[\forall i\le R:\ T^{(i)}\ \text{fails to 1-respect some minimal global minimum cut } S\not\ni r\Bigr]\le2^{-R}.$$
--
--   By `one_respect_minimal_global_cuts_sharp`, a single sample fails with probability at most $\frac{(n-1)(n-2)}{2}2^{-t}\le\frac14$. It therefore succeeds with probability greater than $\frac12$, and `repetition_amplification` gives the bound. This is the global-cut counterpart of `amplified_simultaneous_minimal_cuts` for the case of Theorem 1.1 in which the minimum cut avoids $r$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: constant success probability per sample, amplified by independent repetition) for the event that one sample 1-respects all inclusion-minimal global minimum cuts avoiding r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem amplified_simultaneous_minimal_global_cuts {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 2 * n ^ 2 ≤ 2 ^ t) (R : ℕ) :
    ∑ x : Fin R → Finset (Fin m),
      (∏ i, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) (x i)).toReal) *
        (if ∀ i, ∃ S, IsMinimumCut G w S ∧
            (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧ r ∉ S ∧ ¬ OneRespects G (x i) S
          then 1 else 0) ≤ (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
