-- Prove2me | Theorems.hex_e5.hex_68.Thm_DirectedGlobalMincut_Sampling_repetition_count_sharp
-- name    : DirectedGlobalMincut.Sampling.repetition_count_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:24:34.705224+00:00
-- url     : https://prove2.me/theorems/e568d267-c092-56cc-97bd-7e3ab67eb271
-- title:
--   Sharpness of repetition: $R$ samples with marginals $x$ all miss $S$ w.p. exactly $2^{-R}$
-- statement:
--   The repetition count in the proof of Theorem 1.1 is sharp for the analysis.
--
--   There is a directed graph $G$ on $3$ vertices with root $0$ and $4$ arcs ($0\to1$, $0\to2$, $1\to2$, $2\to1$), a point $x$ of its arborescence polytope, and the rooted cut $S=\{1,2\}$ with
--   $$x(\delta^{\mathrm{in}}(S))=\tfrac32,$$
--   such that **every** probability distribution on spanning $0$-arborescences with marginals exactly $x$ has the following property. Draw $R$ independent trees from it. The probability that none of them $1$-respects $S$ is exactly
--   $$2^{-R}.$$
--
--   The proof of Theorem 1.1 guarantees per-sample success probability above $1/2$ when the expected crossing number is below $3/2$, and then repeats independently $O(\log n)$ times. This example sits exactly at the threshold: success probability exactly $1/2$, so reaching failure probability $n^{-c}$ needs $c\log_2n$ repetitions. A logarithmic number of repetitions is therefore necessary for this style of argument.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: per-sample success probability > 1/2 and 'Repeat the above independently O(log n) times'; sharpness: for a concrete graph every tree distribution with the given marginals has R-sample failure probability exactly 2^{-R}; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem repetition_count_sharp :
    ∃ (G : Graph 3 4) (x : Fin 4 → ℝ) (S : Finset (Fin 3)),
      x ∈ arborescencePolytope G 0 ∧ IsRootedCut 0 S ∧ ∑ e ∈ G.enteringArcs S, x e = 3 / 2 ∧
      ∀ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin 4)), (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        (∀ i, IsTree G 0 (U i)) → (∀ e, ∑ i, c i * incidence (U i) e = x e) →
        ∀ R : ℕ, ∑ σ : Fin R → Fin k, (∏ i, c (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) = (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
