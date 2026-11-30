-- Prove2me | Theorems.hex_f5.hex_9c.Thm_FoundationsML_MultiClass_decision_tree_root_fragment_leaf_combination_claim
-- name    : FoundationsML.MultiClass.decision_tree_root_fragment_leaf_combination_claim
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:09.250131+00:00
-- url     : https://prove2.me/theorems/f59cc9cb-dfea-5c86-a79c-40e77cc9f006
-- title:
--   Leaf combination step of the decision-tree root-fragment bound with constant $2$ (Mansour–McAllester, Theorem 3, as printed; false)
-- statement:
--   This records the combination step in the proof of Theorem 3 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000), with the constant $2$ in front of $\sqrt{\ln(2/\delta)/|S_v|}$ as it appears in the statement of Theorem 3. **The step is false as stated.**
--
--   The setting is that of `decision_tree_root_fragment_leaf_combination`. $R$ is a finite set of leaves and $n=|S|>0$. For each leaf $v$, $s_v=|S_v|>0$, $\hat p_v=s_v/n$, $a_v=|A_v|\ge0$, $t_v=|T_v|\ge0$, $q_v\in[0,1]$, and $L=\ln(2/\delta)\ge0$. Assume formulas (2) and (3) of the source:
--   $$
--   q_v-\hat q_v\le\sqrt{\frac{(a_v+t_v)\ln2+L}{2s_v}},\qquad p_v-\hat p_v\le\hat p_v\left[\sqrt{\frac{2(a_v\ln2+L)}{s_v}}+\frac{2(a_v\ln2+L)}{s_v}\right].
--   $$
--   The claim is that then
--   $$
--   \sum_{v\in R}p_vq_v-\sum_{v\in R}\hat p_v\hat q_v\le\sum_{v\in R}\frac{s_v}{n}\left(\sqrt{\frac{(\ln2)\,t_v}{2s_v}}+2\sqrt{\frac{a_v}{s_v}}+2\frac{a_v}{s_v}+2\sqrt{\frac{L}{s_v}}+\frac{2L}{s_v}\right).
--   $$
--
--   Formulas (2) and (3) together contribute $\bigl(\sqrt2+1/\sqrt2\bigr)\sqrt{L/s_v}=\tfrac{3}{\sqrt2}\sqrt{L/s_v}$, which exceeds $2\sqrt{L/s_v}$. The corrected step, with coefficient $3/\sqrt2$, is `decision_tree_root_fragment_leaf_combination`.
--
--   **Formalization Note** Sample counts and encoding lengths are real numbers; the high-probability events (2) and (3) are hypotheses.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Theorem 3 (p. 71) and its proof (p. 73, formulas (2), (3) and final displays)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem decision_tree_root_fragment_leaf_combination_claim {ι : Type} (R : Finset ι) (n L : ℝ)
    (hn : 0 < n) (hL : 0 ≤ L) (s a t p q ph qh : ι → ℝ)
    (hs : ∀ v ∈ R, 0 < s v) (ha : ∀ v ∈ R, 0 ≤ a v) (ht : ∀ v ∈ R, 0 ≤ t v)
    (hph : ∀ v ∈ R, ph v = s v / n)
    (hq0 : ∀ v ∈ R, 0 ≤ q v) (hq1 : ∀ v ∈ R, q v ≤ 1)
    (h2 : ∀ v ∈ R, q v - qh v ≤ Real.sqrt (((a v + t v) * Real.log 2 + L) / (2 * s v)))
    (h3 : ∀ v ∈ R, p v - ph v ≤
      ph v * (Real.sqrt (2 * (a v * Real.log 2 + L) / s v) + 2 * (a v * Real.log 2 + L) / s v)) :
    ∑ v ∈ R, p v * q v - ∑ v ∈ R, ph v * qh v ≤
      ∑ v ∈ R, s v / n * (Real.sqrt (Real.log 2 * t v / (2 * s v)) +
        2 * Real.sqrt (a v / s v) + 2 * (a v / s v) + 2 * Real.sqrt (L / s v) + 2 * L / s v) := by sorry

end FoundationsML.MultiClass
