-- Prove2me | Theorems.hex_e0.hex_68.Thm_FoundationsML_MultiClass_margin_misclassification_iff_and_margin_loss_le
-- name    : FoundationsML.MultiClass.margin_misclassification_iff_and_margin_loss_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:17.720702+00:00
-- url     : https://prove2.me/theorems/e06817a3-c7c6-4ec8-bbd4-1146a3778dc0
-- title:
--   $h$ misclassifies $(x,y)$ iff $\rho_h(x,y)\le 0$, and $\widehat R_{S,\rho}(h)\le\frac1m\sum_i 1_{\rho_h\le\rho}$ (9.6)
-- statement:
--   This formalizes two elementary facts stated in Section 9.2, right after the definition of the multi-class margin.
--
--   Let $\mathcal Y$ be a finite label set with $|\mathcal Y|\ge2$ and let $h:\mathcal X\times\mathcal Y\to\mathbb R$ be a scoring function, with margin
--   $$
--   \rho_h(x,y)=h(x,y)-\max_{y'\ne y}h(x,y').
--   $$
--
--   1. **Misclassification.** $h$ misclassifies $(x,y)$, in the sense that $y$ is not the unique maximizer of $h(x,\cdot)$, if and only if $\rho_h(x,y)\le0$. That is,
--   $$
--   \rho_h(x,y)\le0\iff\exists\,y'\ne y:\ h(x,y)\le h(x,y').
--   $$
--   2. **Inequality (9.6).** For every $\rho>0$, every sample $S=(x_1,\dots,x_m)$ and every target labeling $f$, the empirical margin loss (9.5) satisfies
--   $$
--   \widehat R_{S,\rho}(h)=\frac1m\sum_{i=1}^m\Phi_\rho\big(\rho_h(x_i,f(x_i))\big)\le\frac1m\sum_{i=1}^m\mathbf 1_{\rho_h(x_i,f(x_i))\le\rho}.
--   $$
--
--   So the empirical margin loss is at most the fraction of training points that are misclassified, or correctly classified with confidence at most $\rho$.
--
--   **Formalization Note** The platform definitions `MarginFunction` (maximum taken as `sSup` over the labels $y'\ne y$) and `EmpiricalMarginLoss` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2` are used. Ties in the argmax count as misclassification.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.2, definition of ρ_h and eqs. (9.5)-(9.6), pp. 215-216

import Mathlib
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2

namespace FoundationsML.MultiClass

theorem margin_misclassification_iff_and_margin_loss_le {X Y : Type*} [Fintype Y] [Nontrivial Y] {m : ℕ}
    (h : X × Y → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (S : Fin m → X) (f : X → Y) :
    (∀ (x : X) (y : Y), MarginFunction h x y ≤ 0 ↔ ∃ y', y' ≠ y ∧ h (x, y) ≤ h (x, y')) ∧
    EmpiricalMarginLoss ρ S f h ≤
      (1 / (m : ℝ)) * ∑ i, (if MarginFunction h (S i) (f (S i)) ≤ ρ then (1 : ℝ) else 0) := by sorry

end FoundationsML.MultiClass
