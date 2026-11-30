-- Prove2me | Theorems.hex_f9.hex_45.Thm_FoundationsML_MultiClass_decision_tree_leaf_loss_splitting_criteria
-- name    : FoundationsML.MultiClass.decision_tree_leaf_loss_splitting_criteria
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:04:19.270726+00:00
-- url     : https://prove2.me/theorems/f945fbbd-0dad-569b-80fd-6ad22492895a
-- title:
--   Leaf-loss minimizers: logistic↔entropy (C4.5), square↔Gini (CART), exponential↔Kearns–Mansour
-- statement:
--   This is the link between decision-tree splitting criteria and margin losses described in Section 2 of Allwein, Schapire and Singer (2000), pp. 117–118.
--
--   Consider a leaf $j$ of a decision tree reached by a fraction $p>0$ of positive and a fraction $q>0$ of negative training examples. Suppose the leaf outputs a real number $f$, used as a margin-based prediction. The empirical loss contributed by the leaf is $p\,L(f)+q\,L(-f)$ for a margin loss $L$.
--
--   **Statement.**
--   1. *Logistic loss and C4.5 (entropy).* For every $f\in\mathbb R$,
--   $$p\ln(1+e^{-2f})+q\ln(1+e^{2f})\;\ge\;p\ln\frac{p+q}{p}+q\ln\frac{p+q}{q}.$$
--   Equality holds at $f^*=\tfrac12\ln(p/q)$. The minimum value is the leaf's contribution to the entropy criterion, Eq. (2) of the paper.
--   2. *Square loss and CART (Gini index).* For every $f$,
--   $$p(1-f)^2+q(1+f)^2\;\ge\;\frac{4pq}{p+q},$$
--   with equality at $f^*=(p-q)/(p+q)$. The minimum is (four times) the leaf's Gini impurity weight $pq/(p+q)$.
--   3. *Exponential loss and Kearns–Mansour.* For every $f$,
--   $$p\,e^{-f}+q\,e^{f}\;\ge\;2\sqrt{pq},$$
--   with equality at $f^*=\tfrac12\ln(p/q)$. The minimum is the Kearns–Mansour splitting criterion.
--
--   In each case the sign of the optimal $f^*$ is $\mathrm{sign}(p-q)$, which is the hard prediction rule of the tree. The paper uses these identities to argue that C4.5, CART and the Kearns–Mansour rule are margin-based learning algorithms with logistic, square and exponential loss respectively. Their multiclass extensions are therefore covered by the output-coding analysis.
--
--   **Formalization Note.** The six conjuncts are, in order: the logistic lower bound, the logistic minimum value, the square-loss lower bound, the square-loss minimum value, the exponential lower bound, and the exponential minimum value.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 2 ('Decision trees'), pp. 117-118, Eq. (2) and the paragraph following it

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_leaf_loss_splitting_criteria (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∀ f : ℝ, p * Real.log (1 + Real.exp (-2 * ((1 / 2) * Real.log (p / q)))) +
        q * Real.log (1 + Real.exp (2 * ((1 / 2) * Real.log (p / q)))) ≤
      p * Real.log (1 + Real.exp (-2 * f)) + q * Real.log (1 + Real.exp (2 * f))) ∧
    p * Real.log (1 + Real.exp (-2 * ((1 / 2) * Real.log (p / q)))) +
        q * Real.log (1 + Real.exp (2 * ((1 / 2) * Real.log (p / q)))) =
      p * Real.log ((q + p) / p) + q * Real.log ((q + p) / q) ∧
    (∀ f : ℝ, 4 * p * q / (p + q) ≤ p * (1 - f) ^ 2 + q * (1 + f) ^ 2) ∧
    p * (1 - (p - q) / (p + q)) ^ 2 + q * (1 + (p - q) / (p + q)) ^ 2 = 4 * p * q / (p + q) ∧
    (∀ f : ℝ, 2 * Real.sqrt (p * q) ≤ p * Real.exp (-f) + q * Real.exp f) ∧
    p * Real.exp (-((1 / 2) * Real.log (p / q))) + q * Real.exp ((1 / 2) * Real.log (p / q)) =
      2 * Real.sqrt (p * q) := by sorry

end FoundationsML.MultiClass
