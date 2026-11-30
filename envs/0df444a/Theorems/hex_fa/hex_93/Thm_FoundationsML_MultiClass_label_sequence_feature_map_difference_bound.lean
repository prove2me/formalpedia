-- Prove2me | Theorems.hex_fa.hex_93.Thm_FoundationsML_MultiClass_label_sequence_feature_map_difference_bound
-- name    : FoundationsML.MultiClass.label_sequence_feature_map_difference_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:05.07514+00:00
-- url     : https://prove2.me/theorems/fa938774-0b4a-5764-b5e5-4ca831be602b
-- title:
--   HMM joint feature map: $\|\Psi(x,y)-\Psi(x,y')\|^2\le2T^2(R^2+\eta^2)$ (Tsochantaridis et al., Prop. 25)
-- statement:
--   This is Proposition 25 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005). It bounds the difference of HMM-type joint feature vectors in label sequence learning.
--
--   Let $x=(x^1,\dots,x^T)$ be an input sequence with feature vectors $\Phi(x^t)\in\mathbb R^D$, and let $y=(y^1,\dots,y^T)$ be a label sequence over $K$ labels, with canonical label vectors $\Lambda_c(k)=e_k\in\mathbb R^K$. For a weight $\eta\in\mathbb R$ on the label–label interactions, the joint feature map concatenates emission and transition features:
--   $$
--   \Psi(x,y)=\Bigl(\ \sum_{t=1}^T\Phi(x^t)\otimes\Lambda_c(y^t),\ \ \eta\sum_{t=1}^{T-1}\Lambda_c(y^t)\otimes\Lambda_c(y^{t+1})\Bigr).
--   $$
--   If $\|\Phi(x^t)\|\le R$ for all $t$ (in the source $R_i=\max_t\|\Phi(x_i^t)\|$), then for any two label sequences $y,y'$
--   $$
--   \|\Psi(x,y)-\Psi(x,y')\|^2\ \le\ 2T^2\,(R^2+\eta^2).
--   $$
--
--   Through Theorem 18 of the source, this bound controls the number of cutting-plane iterations for structural SVMs on label sequences (HMM-SVMs). The bound does not depend on the number $K^T$ of label sequences.
--
--   **Formalization Note** Sequences are functions on $\mathbb N$ and only times $t<T$ enter. Coordinates of $\Psi$ are indexed by $(\mathrm{Fin}\,D\times\mathrm{Fin}\,K)\oplus(\mathrm{Fin}\,K\times\mathrm{Fin}\,K)$: entry $(d,k)$ of the emission block is $\sum_t\Phi_d(x^t)\mathbb 1\{y^t=k\}$, and entry $(k,l)$ of the transition block is $\eta\,\#\{t<T-1: y^t=k,\ y^{t+1}=l\}$.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.3 (label sequence learning), feature map of Section 4.3.1 and Proposition 25, pp. 1474-1475

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem label_sequence_feature_map_difference_bound {D K : ℕ} (T : ℕ) (Φ : ℕ → Fin D → ℝ) (η R : ℝ)
    (hR : ∀ t < T, ∑ d, Φ t d ^ 2 ≤ R ^ 2) (y y' : ℕ → Fin K) :
    let Ψ : (ℕ → Fin K) → (Fin D × Fin K) ⊕ (Fin K × Fin K) → ℝ := fun z =>
      Sum.elim (fun p => ∑ t ∈ range T, Φ t p.1 * (if z t = p.2 then 1 else 0))
        (fun q => η * ∑ t ∈ range (T - 1), (if z t = q.1 ∧ z (t + 1) = q.2 then 1 else 0))
    ∑ p, (Ψ y p - Ψ y' p) ^ 2 ≤ 2 * T ^ 2 * (R ^ 2 + η ^ 2) := by sorry

end FoundationsML.MultiClass
