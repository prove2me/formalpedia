-- Prove2me | Theorems.hex_f2.hex_56.Thm_FoundationsML_MultiClass_ecoc_adaboost_mo_margin_bound
-- name    : FoundationsML.MultiClass.ecoc_adaboost_mo_margin_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:36:35.555483+00:00
-- url     : https://prove2.me/theorems/f2560e8c-ce65-4fcd-bcb2-354f1b2ad067
-- title:
--   AdaBoost.MO training-margin bound (Allwein–Schapire–Singer Thm 6)
-- statement:
--   This is Theorem 6 of Allwein, Schapire and Singer (2000). It bounds the training margins of AdaBoost.MO, the version of AdaBoost that uses output coding with loss-based decoding.
--
--   **Setting.** Let $\mathcal Y$ be a finite label set with at least two elements, and let $M\in\{-1,+1\}^{\mathcal Y\times \ell}$ be a coding matrix with $\ell\ge1$ columns. Suppose $\rho>0$ is at most the minimum Hamming distance between distinct rows:
--   $$\rho\le \Delta(M(r),M(r'))=\sum_{s=1}^{\ell}\frac{1-M(r,s)M(r',s)}{2}\qquad (r\ne r').$$
--   The training sample is $(x_1,y_1),\dots,(x_m,y_m)$ with $m\ge1$. AdaBoost.MO runs AdaBoost.MH on the $m\ell$ binary examples $((x_i,s),M(y_i,s))$. In round $t=1,\dots,T$ (with $T\ge1$) it receives a base hypothesis $h_t:X\times\{1,\dots,\ell\}\to\{-1,+1\}$ whose weighted binary training error satisfies $0<\varepsilon_t<1/2$. It then sets
--   $$\alpha_t=\tfrac12\ln\frac{1-\varepsilon_t}{\varepsilon_t}.$$
--   Write $\eta=\sum_{t}\alpha_t$ and $F(x,s)=\sum_t\alpha_t h_t(x,s)$, so that $F=\eta f$ in the paper's notation. The vote for label $r$ on $x$ is
--   $$\nu(f,\eta,x,r)=-\frac1\eta\ln\Big(\frac1\ell\sum_{s=1}^{\ell}e^{-M(r,s)F(x,s)}\Big).$$
--   The margin of $(x,y)$ is
--   $$M_{f,\eta}(x,y)=\tfrac12\big(\nu(f,\eta,x,y)-\max_{r\neq y}\nu(f,\eta,x,r)\big).$$
--
--   **Statement.** For every real $\theta$,
--   $$\Pr_{S}\big[M_{f,\eta}(x,y)\le\theta\big]\;\le\;\frac{\ell}{\rho}\prod_{t=1}^{T}2\sqrt{\varepsilon_t^{\,1-\theta}(1-\varepsilon_t)^{1+\theta}}.$$
--   Here $\Pr_S$ is the fraction of training examples.
--
--   If $\varepsilon_t\le 1/2-\gamma$ and $\theta$ is small, each factor is below $1$. The fraction of training examples with margin at most $\theta$ then decays exponentially in $T$. Combined with the margin-based generalization bound (Theorem 3 of the paper), this explains why boosting with output codes keeps improving.
--
--   **Formalization Note.** The weighted errors $\varepsilon_t$, the coefficients $\alpha_t$ and the combined function $F$ are the AdaBoost.MH objects `MHEpsilon`, `AdaBoostAlpha` and `MHEnsemble`, applied to the relabeled sample with labels $M(y_i,s)$. $\Pr_S$ is written as a cardinality divided by $m$, and the product $\prod_t 2(\cdot)$ is written as $2^T\prod_t(\cdot)$. The paper states the bound for $\theta\ge0$; the formal statement allows every real $\theta$. The hypothesis $\varepsilon_t<1/2$ guarantees $\eta>0$.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, Theorem 6, p. 131 (margin definition p. 126, Eqs. (16)-(17); rho as in Eq. (6))

import Mathlib
import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH

open FoundationsML.Boosting

namespace FoundationsML.MultiClass

theorem ecoc_adaboost_mo_margin_bound {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m ℓ : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, M r s = 1 ∨ M r s = -1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (S : Fin m → X) (y : Fin m → Y)
    (T : ℕ) (hT : 0 < T) (h : ℕ → X × Fin ℓ → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hweak : ∀ t < T, 0 < MHEpsilon S (fun i s => M (y i) s) h t ∧
      MHEpsilon S (fun i s => M (y i) s) h t < 1 / 2)
    (θ : ℝ) :
    ((Finset.univ.filter fun i : Fin m =>
        (1 / 2) * (-(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
            (MHEpsilon S (fun i s => M (y i) s) h t)) *
          Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M (y i) s *
            MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
                (MHEpsilon S (fun i s => M (y i) s) h t)) *
              Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M r s *
                MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))))) ≤ θ).card : ℝ) / m ≤
      ((ℓ : ℝ) / ρ) * (2 ^ T * ∏ t ∈ Finset.range T,
        Real.sqrt ((MHEpsilon S (fun i s => M (y i) s) h t) ^ (1 - θ) *
          (1 - MHEpsilon S (fun i s => M (y i) s) h t) ^ (1 + θ))) := by sorry

end FoundationsML.MultiClass
