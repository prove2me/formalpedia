-- Prove2me | Theorems.hex_f1.hex_e6.Thm_FoundationsML_MultiClass_decision_tree_gini_split_drop
-- name    : FoundationsML.MultiClass.decision_tree_gini_split_drop
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:39:46.98096+00:00
-- url     : https://prove2.me/theorems/f1e68018-b1c0-582e-8fa1-785c9134cf40
-- title:
--   Kearns–Mansour Lemma 5: Gini potential drop $\ge16\gamma^2(q(1-q))^2$ under a weak split
-- statement:
--   This is Lemma 5 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 10. It is the Gini case of their analysis of how much a split decreases the potential. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result.
--
--   **Setting.** Let $G(q)=4q(1-q)$ be the Gini splitting criterion. A leaf with positive-label probability $q\in[0,1]$ is split into two children. A fraction $\tau\in[0,1]$ of the leaf's mass goes to the second child, and the children's positive-label probabilities are $q-\tau\delta$ and $q+(1-\tau)\delta$. The local drop in potential is
--   $$\Delta_G(q,\tau,\delta)=G(q)-(1-\tau)G(q-\tau\delta)-\tau G(q+(1-\tau)\delta).$$
--   This is Eq. (11) of the paper.
--
--   **Statement.**
--   1. $\Delta_G(q,\tau,\delta)=4\tau(1-\tau)\delta^2$.
--   2. If $\gamma\ge0$ and the split satisfies the constraint $\tau(1-\tau)\delta\ge\gamma q(1-q)$ (provided by Lemma 2 of the paper under the Weak Hypothesis Assumption with advantage $\gamma$), then
--   $$\Delta_G(q,\tau,\delta)\ge16\gamma^2\big(q(1-q)\big)^2.$$
--
--   In terms of the potential, $16\gamma^2(q(1-q))^2=\gamma^2G(q)^2$. Each weak split therefore reduces the Gini potential of a leaf by at least $\gamma^2$ times its square. This is what drives the Gini bound on tree size in Theorem 1 of the paper.
--
--   **Formalization Note.** The paper derives Part 1 from its Taylor-expansion Lemma 3 with $G''=-8$ and $G'''=0$. Here it is an exact polynomial identity.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 10, Section 5.3, Lemma 5 (Eqs. (19)-(21)), with Delta_G of Eq. (11). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_gini_split_drop (q τ δ γ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hγ : 0 ≤ γ) (hc : γ * (q * (1 - q)) ≤ τ * (1 - τ) * δ) :
    let G : ℝ → ℝ := fun x => 4 * x * (1 - x)
    G q - (1 - τ) * G (q - τ * δ) - τ * G (q + (1 - τ) * δ) = 4 * τ * (1 - τ) * δ ^ 2 ∧
      16 * γ ^ 2 * (q * (1 - q)) ^ 2 ≤
        G q - (1 - τ) * G (q - τ * δ) - τ * G (q + (1 - τ) * δ) := by sorry

end FoundationsML.MultiClass
