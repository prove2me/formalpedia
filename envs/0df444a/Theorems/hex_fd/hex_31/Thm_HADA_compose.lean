-- Prove2me | Theorems.hex_fd.hex_31.Thm_HADA_compose
-- name    : HADA.compose
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:05.514018+00:00
-- url     : https://prove2.me/theorems/fd31a8de-f595-53e0-92ad-9efc432bc485
-- title:
--   Advanced composition for interleaved pure-DP components
-- statement:
--   Let the transcripts range over a countable set with a valid subset $V$. For each assignment $b:C\to\{0,1\}$ of neighbouring datasets to the components, the hybrid law $1_V(T)\prod_c\pi_c(b_c,T)$ has total mass $1$. Components outside $R$ do not depend on the dataset, and every $c\in R$ satisfies $e^{-\varepsilon_0}\le\pi_c(1,T)/\pi_c(0,T)\le e^{\varepsilon_0}$ on $V$. If
--   $$\varepsilon\ge\varepsilon_0\sqrt{2|R|\ln(1/\delta)}+|R|\varepsilon_0^2/2,$$
--   then for every event $A$, $P_0(A)\le e^{\varepsilon}P_1(A)+\delta$, where $P_b$ is the hybrid law with all components using dataset $b$.
--
--   The proof simulates every component by randomized response followed by post-processing.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Lemma 2.7 (advanced and concurrent composition [BS16, VW21]), p.13

import Mathlib

set_option autoImplicit false

namespace HADA

theorem compose {C 𝒯 : Type} [Fintype C] [Countable 𝒯]
    (R : Finset C) (ε0 ε δ : ℝ) (hε0 : 0 ≤ ε0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : ε0 * Real.sqrt (2 * R.card * Real.log (1 / δ)) + R.card * ε0 ^ 2 / 2 ≤ ε)
    (V : Set 𝒯) (π : C → Bool → 𝒯 → ENNReal) (hle : ∀ c b T, π c b T ≤ 1)
    (hirr : ∀ c ∉ R, ∀ T ∈ V, π c true T = π c false T)
    (hdp : ∀ c ∈ R, ∀ T ∈ V, π c true T ≤ ENNReal.ofReal (Real.exp ε0) * π c false T ∧
      π c false T ≤ ENNReal.ofReal (Real.exp ε0) * π c true T)
    (hsum : ∀ b : C → Bool, ∑' T, V.indicator (fun T => ∏ c, π c (b c) T) T = 1)
    (A : Set 𝒯) :
    ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c false T) T ≤
      ENNReal.ofReal (Real.exp ε) * ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c true T) T +
        ENNReal.ofReal δ := by sorry

end HADA
