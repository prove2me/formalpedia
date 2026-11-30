-- Prove2me | Theorems.hex_eb.hex_3c.Thm_FoundationsML_MultiClass_crf_objective_sandwich_m3n
-- name    : FoundationsML.MultiClass.crf_objective_sandwich_m3n
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:58.903217+00:00
-- url     : https://prove2.me/theorems/eb3c09f3-e3e4-5784-b40c-8f68c388b4e5
-- title:
--   CRF penalty is sandwiched: $\ell^{\rm M3N}\le\ell^{\rm CRF}\le\ell^{\rm M3N}+\log|\mathcal Y|$
-- statement:
--   This makes precise the statement of Section 9.5 that the CRF problem (9.24) is similar to M3N (9.22) "modulo the replacement of the max operator with the soft-max function".
--
--   Let $\mathcal Y$ be a finite label set with $|\mathcal Y|\ge2$, $\Phi:\mathcal X\times\mathcal Y\to\mathbb R^N$ a joint feature map, and $L:\mathcal Y\times\mathcal Y\to\mathbb R$ a loss with $L\ge0$ and $L(y,y)=0$. For $w\in\mathbb R^N$ and an example $(x_i,y_i)$ write $\Delta_i(y)=w\cdot[\Phi(x_i,y_i)-\Phi(x_i,y)]$, and define the per-example M3N and CRF penalties
--   $$
--   \ell^{\rm M3N}_i=\max_{y\ne y_i}\max\big(0,L(y_i,y)-\Delta_i(y)\big),\qquad
--   \ell^{\rm CRF}_i=\log\sum_{y\in\mathcal Y}\exp\big(L(y_i,y)-\Delta_i(y)\big).
--   $$
--   Then
--
--   1. $\ell^{\rm M3N}_i\le\ell^{\rm CRF}_i\le\ell^{\rm M3N}_i+\log|\mathcal Y|$;
--   2. for every $y'\in\operatorname{argmax}_y w\cdot\Phi(x_i,y)$, $L(y_i,y')\le\ell^{\rm CRF}_i$.
--
--   Consequently, the CRF objective (9.24) lies between the M3N objective (9.22) and the M3N objective plus $Cm\log|\mathcal Y|$, and it upper-bounds the empirical structured loss of the linear predictor (9.20).
--
--   **Formalization Note** Feature vectors live in `EuclideanSpace ℝ (Fin N)`; the maximum over $y\ne y_i$ is `Finset.sup'` over `Finset.univ.erase yi`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5, eqs. (9.22) and (9.24) and the discussion following (9.24), p. 235

import Mathlib

namespace FoundationsML.MultiClass

theorem crf_objective_sandwich_m3n {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {N : ℕ}
    (Φ : X → Y → EuclideanSpace ℝ (Fin N)) (L : Y → Y → ℝ)
    (hL0 : ∀ y y', 0 ≤ L y y') (hLd : ∀ y, L y y = 0)
    (w : EuclideanSpace ℝ (Fin N)) (x : X) (yi : Y) :
    (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty (fun y =>
        max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) ≤
      Real.log (∑ y, Real.exp (L yi y - inner ℝ w (Φ x yi - Φ x y))) ∧
    Real.log (∑ y, Real.exp (L yi y - inner ℝ w (Φ x yi - Φ x y))) ≤
      (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty (fun y =>
        max 0 (L yi y - inner ℝ w (Φ x yi - Φ x y))) + Real.log (Fintype.card Y) ∧
    (∀ y' : Y, (∀ y, inner ℝ w (Φ x y) ≤ inner ℝ w (Φ x y')) →
      L yi y' ≤ Real.log (∑ y, Real.exp (L yi y - inner ℝ w (Φ x yi - Φ x y)))) := by sorry

end FoundationsML.MultiClass
