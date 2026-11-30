-- Prove2me | Theorems.hex_dd.hex_e9.Thm_FoundationsML_MultiClass_ecoc_loss_decoding_training_error_bound
-- name    : FoundationsML.MultiClass.ecoc_loss_decoding_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:52:44.872443+00:00
-- url     : https://prove2.me/theorems/dde9acdd-4b87-4418-9b4e-3a1ba7f75338
-- title:
--   ECOC with loss-based decoding: training error $\le c\,\bar\varepsilon/(\rho L(0))$
-- statement:
--   This is the empirical-error bound for error-correcting output codes with loss-based decoding, cited in the chapter notes (Allwein, Schapire and Singer, 2000).
--
--   Let $\mathcal Y$ be the label set and $M\in\{-1,0,+1\}^{\mathcal Y\times c}$ a coding matrix with $c$ columns. Let $f_1,\dots,f_c:\mathcal X\to\mathbb R$ be the real-valued binary hypotheses, one per column. Let $L:\mathbb R\to[0,\infty)$ be a nonnegative margin loss satisfying
--   $$
--   L(z)+L(-z)\ge 2L(0)\qquad\text{for all } z\in\mathbb R ,
--   $$
--   which holds, for example, for every convex $L$. For rows $u,v$ of $M$, the generalized Hamming distance is
--   $$
--   \Delta(u,v)=\sum_{s=1}^c\frac{1-u_sv_s}{2},
--   $$
--   and $\rho$ is any lower bound on $\Delta(M(r),M(r'))$ over pairs of distinct labels $r\neq r'$. Let $h$ be a loss-based decoder, i.e. for every $x$ the label $h(x)$ minimizes $r\mapsto\sum_s L(M(r,s)f_s(x))$. For a sample $(x_1,y_1),\dots,(x_m,y_m)$, write the average binary loss as
--   $$
--   \bar\varepsilon=\frac1{mc}\sum_{i=1}^m\sum_{s=1}^cL\bigl(M(y_i,s)f_s(x_i)\bigr).
--   $$
--   Then:
--
--   1. $\bigl|\{i: h(x_i)\neq y_i\}\bigr|\cdot\rho\,L(0)\le\sum_{i}\sum_{s}L(M(y_i,s)f_s(x_i))$;
--   2. if $m,c\ge1$, $L(0)>0$ and $\rho>0$, the training error satisfies
--   $$
--   \frac1m\bigl|\{i: h(x_i)\neq y_i\}\bigr|\le\frac{c\,\bar\varepsilon}{\rho\,L(0)} .
--   $$
--
--   This is Theorem 1 of Allwein, Schapire and Singer, the "bound on the empirical error" for margin-based losses referred to in the chapter notes. It quantifies the error-correcting effect of a code with large minimum row distance in the ECOC framework of Section 9.4.3.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, Theorem 1 with Eqs. (3), (5), (6), (7), pp. 121-122; cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Section 9.6 Chapter notes, p. 236, and the ECOC framework of Section 9.4.3

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_loss_decoding_training_error_bound {X Y : Type*} [DecidableEq Y] {m c : ℕ}
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z))
    (ρ : ℝ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, L (M (h x) s * f s x) ≤ ∑ s, L (M l s * f s x))
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) * (ρ * L 0) ≤
      ∑ i, ∑ s, L (M (y i) s * f s (x i)) ∧
    (0 < m → 0 < c → 0 < L 0 → 0 < ρ →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) / (ρ * L 0)) := by sorry

end FoundationsML.MultiClass
