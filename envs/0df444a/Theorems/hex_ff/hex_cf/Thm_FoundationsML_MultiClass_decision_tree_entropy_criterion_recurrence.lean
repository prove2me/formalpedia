-- Prove2me | Theorems.hex_ff.hex_cf.Thm_FoundationsML_MultiClass_decision_tree_entropy_criterion_recurrence
-- name    : FoundationsML.MultiClass.decision_tree_entropy_criterion_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:39:07.482083+00:00
-- url     : https://prove2.me/theorems/ffcf98db-c1d4-4bee-b3fd-e6a2739ea0a0
-- title:
--   Entropy-criterion recurrence: $t\ge(1/\epsilon)^{4\log_2(4/\epsilon)/\gamma^2}$ splits suffice (Kearns–Mansour Theorem 9)
-- statement:
--   This is the recurrence step of Theorem 9 in Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), pp. 12–13, for the entropy splitting criterion $G(q)=H(q)$. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result. Here it is stated with the corrected inverse-entropy bound $H^{-1}(y)\ge y/(2\log_2(4/y))$; see `decision_tree_entropy_inverse_bound_corrected`.
--
--   **Setting.** Let $G_t\ge0$ be the potential (the weighted entropy of the leaves) of the tree after $t$ splits. It is normalized so that $G_1\le1$. The Weak Hypothesis Assumption with advantage $\gamma\in(0,1]$ gives, for every $t\ge1$,
--   $$G_{t+1}\le G_t-\frac{\gamma^2G_t}{4t\log_2(4/G_t)}.$$
--   This is Eq. (44) of the source, with $2/G_t$ replaced by $4/G_t$.
--
--   **Statement.** For every $\epsilon\in(0,1]$ and every $t\ge1$,
--   $$t\ge\Big(\frac1\epsilon\Big)^{4\log_2(4/\epsilon)/\gamma^2}\quad\Longrightarrow\quad G_t\le\epsilon.$$
--
--   This is the bound $t\ge(1/\epsilon)^{c\log(1/\epsilon)/\gamma^2}$ of Theorem 9 with $c=4$, written with $\log_2(4/\epsilon)$ in place of $\log(1/\epsilon)$. Since $\epsilon_t\le G_t$, the training error of the tree is then at most $\epsilon$. The form $\log_2(4/\epsilon)$ also keeps the statement meaningful as $\epsilon\to1$, where $\log(1/\epsilon)\to0$.
--
--   **Formalization Note.** When $G_t=0$, Lean's conventions $4/0=0$ and $\log_20=0$ make the hypothesis read $G_{t+1}\le0$. This matches the fact that a tree with zero potential stays at zero.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, pp. 12-13, Theorem 9, Eqs. (41)-(44), with the corrected inverse-entropy bound. Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_criterion_recurrence (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (G : ℕ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : G 1 ≤ 1)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      G (t + 1) ≤ G t - γ ^ 2 * G t / (4 * t * Real.logb 2 (4 / G t))) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t →
      (1 / ε) ^ (4 * Real.logb 2 (4 / ε) / γ ^ 2) ≤ (t : ℝ) → G t ≤ ε := by sorry

end FoundationsML.MultiClass
