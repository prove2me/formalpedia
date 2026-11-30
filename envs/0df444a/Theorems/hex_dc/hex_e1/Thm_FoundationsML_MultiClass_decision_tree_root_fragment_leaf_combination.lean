-- Prove2me | Theorems.hex_dc.hex_e1.Thm_FoundationsML_MultiClass_decision_tree_root_fragment_leaf_combination
-- name    : FoundationsML.MultiClass.decision_tree_root_fragment_leaf_combination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:08.32156+00:00
-- url     : https://prove2.me/theorems/dce1b1f3-15b2-53d9-9411-94d2687f7a30
-- title:
--   Leaf-by-leaf combination step of the decision-tree root-fragment bound, with corrected constant $3/\sqrt2$ (Mansour–McAllester, proof of Theorem 3)
-- statement:
--   This is the deterministic combination step in the proof of Theorem 3 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000), with the constant made precise.
--
--   Let $R$ be a finite set of leaves of a root fragment of a decision tree $T$, and let $|S|=n>0$ be the sample size. For each leaf $v$:
--
--   1. $s_v=|S_v|>0$ is the number of sample points reaching $v$, and $\hat p_v=s_v/n$;
--   2. $a_v=|A_v|\ge0$ is the encoding length of the path predicate of $v$, and $t_v=|T_v|\ge0$ is the encoding length of the subtree below $v$;
--   3. $p_v$ is the probability of reaching $v$, $q_v\in[0,1]$ is the conditional error of $T_v$ at $v$, and $\hat q_v$ its empirical counterpart.
--
--   Let $L\ge0$ (in the source $L=\ln(2/\delta)$). Assume the two high-probability events of the proof, namely formula (2)
--   $$
--   q_v-\hat q_v\le\sqrt{\frac{(a_v+t_v)\ln2+L}{2s_v}}
--   $$
--   and formula (3)
--   $$
--   p_v-\hat p_v\le\hat p_v\left[\sqrt{\frac{2(a_v\ln2+L)}{s_v}}+\frac{2(a_v\ln2+L)}{s_v}\right].
--   $$
--   Then
--   $$
--   \sum_{v\in R}p_vq_v-\sum_{v\in R}\hat p_v\hat q_v\le\sum_{v\in R}\frac{s_v}{n}\left(\sqrt{\frac{(\ln2)\,t_v}{2s_v}}+\Bigl(\sqrt{2\ln2}+\sqrt{\tfrac{\ln2}{2}}\Bigr)\sqrt{\frac{a_v}{s_v}}+2\ln2\,\frac{a_v}{s_v}+\frac{2L}{s_v}+\frac{3}{\sqrt2}\sqrt{\frac{L}{s_v}}\right),
--   $$
--   and consequently
--   $$
--   \sum_{v\in R}p_vq_v-\sum_{v\in R}\hat p_v\hat q_v\le\sum_{v\in R}\frac{s_v}{n}\left(\sqrt{\frac{(\ln2)\,t_v}{2s_v}}+2\sqrt{\frac{a_v}{s_v}}+2\frac{a_v}{s_v}+\frac{3}{\sqrt2}\sqrt{\frac{L}{s_v}}+\frac{2L}{s_v}\right).
--   $$
--
--   Since $\sum_v p_vq_v$ is the true error of $T$ and $\sum_v\hat p_v\hat q_v$ its training error, this yields the root-fragment bound of Theorem 3. The coefficient of $\sqrt{L/s_v}$ that the argument actually produces is $\sqrt2+1/\sqrt2=3/\sqrt2\approx2.12$, coming from $\sqrt{2L/s_v}$ in (3) and $\sqrt{L/(2s_v)}$ in (2). The source prints $1+\sqrt{(\ln2)/2}$ in its final display and $2$ in the statement of Theorem 3; the companion theorem `decision_tree_root_fragment_leaf_combination_claim` shows that the step with coefficient $2$ fails.
--
--   **Formalization Note** The sample counts and encoding lengths are real numbers; the high-probability events (2) and (3) are taken as hypotheses.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 4, proof of Theorem 3, p. 73 (formulas (2), (3) and the two final displays); statement of Theorem 3 on p. 71

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem decision_tree_root_fragment_leaf_combination {ι : Type*} (R : Finset ι) (n L : ℝ) (hn : 0 < n) (hL : 0 ≤ L)
    (s a t p q ph qh : ι → ℝ)
    (hs : ∀ v ∈ R, 0 < s v) (ha : ∀ v ∈ R, 0 ≤ a v) (ht : ∀ v ∈ R, 0 ≤ t v)
    (hph : ∀ v ∈ R, ph v = s v / n)
    (hq0 : ∀ v ∈ R, 0 ≤ q v) (hq1 : ∀ v ∈ R, q v ≤ 1)
    (h2 : ∀ v ∈ R, q v - qh v ≤ Real.sqrt (((a v + t v) * Real.log 2 + L) / (2 * s v)))
    (h3 : ∀ v ∈ R, p v - ph v ≤
      ph v * (Real.sqrt (2 * (a v * Real.log 2 + L) / s v) + 2 * (a v * Real.log 2 + L) / s v)) :
    ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        (Real.sqrt (2 * Real.log 2) + Real.sqrt (Real.log 2 / 2)) * Real.sqrt (a v / s v) +
        2 * Real.log 2 * (a v / s v) + 2 * L / s v + 3 / Real.sqrt 2 * Real.sqrt (L / s v)) ∧
    ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        2 * Real.sqrt (a v / s v) + 2 * (a v / s v) + 3 / Real.sqrt 2 * Real.sqrt (L / s v) +
        2 * L / s v) := by sorry

end FoundationsML.MultiClass
