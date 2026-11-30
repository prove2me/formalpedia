-- Prove2me | Theorems.hex_db.hex_92.Thm_FoundationsML_MultiClass_decision_tree_entropy_inverse_bound_corrected
-- name    : FoundationsML.MultiClass.decision_tree_entropy_inverse_bound_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:13.490241+00:00
-- url     : https://prove2.me/theorems/db920160-3bbb-570b-b6e4-f2a310c35afa
-- title:
--   Corrected entropy-inverse bound $H^{-1}(y)\ge y/(2\log_2(4/y))$ (Kearns–Mansour Theorem 9)
-- statement:
--   This is a corrected form of the inequality used in the proof of Theorem 9 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 12, for the entropy splitting criterion. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this result. The printed bound $H^{-1}(y)\ge y/(2\log(2/y))$ is false for the paper's normalized entropy; see `decision_tree_entropy_inverse_bound_claim`. Replacing $2/y$ by $4/y$ repairs it.
--
--   **Setting.** Let
--   $$H(x)=-x\log_2x-(1-x)\log_2(1-x)$$
--   be the binary entropy, normalized so that $H(1/2)=1$ as required of a permissible splitting criterion. Let $H^{-1}(y)$ be the unique $x\in[0,1/2]$ with $H(x)=y$.
--
--   **Statement.** For every $x\in(0,1/2]$,
--   $$\frac{H(x)}{2\log_2\!\big(4/H(x)\big)}\le x.$$
--   Equivalently,
--   $$H^{-1}(y)\ge\frac{y}{2\log_2(4/y)}\qquad\text{for all }y\in(0,1].$$
--
--   In the proof of Theorem 9 this bound plays the role of the printed one. It turns the drop $G_{t+1}\le G_t-\gamma^2\epsilon_t/(2t)$ into
--   $$G_{t+1}\le G_t-\frac{\gamma^2G_t}{4t\log_2(4/G_t)},$$
--   and leads to the same type of tree-size bound $t\ge(1/\epsilon)^{c\log(1/\epsilon)/\gamma^2}$, with a different constant $c$.
--
--   **Formalization Note.** Both the entropy and the bound use base-2 logarithms (`Real.logb 2`).
-- source:
--   Correction of the inequality in Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 12, proof of Theorem 9 (after Eq. (42)). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_entropy_inverse_bound_corrected (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)) /
      (2 * Real.logb 2 (4 / (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)))) ≤ x := by sorry

end FoundationsML.MultiClass
