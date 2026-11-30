-- Prove2me | Theorems.hex_e2.hex_12.Thm_FoundationsML_MultiClass_ecoc_margin_vote_scale_discretization
-- name    : FoundationsML.MultiClass.ecoc_margin_vote_scale_discretization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:40:52.44184+00:00
-- url     : https://prove2.me/theorems/e2129e7d-b05e-49aa-a36a-d78638e70879
-- title:
--   Discretizing the vote scale $\eta$ (Allwein–Schapire–Singer Lemma 4)
-- statement:
--   This is Lemma 4 of Allwein, Schapire and Singer (2000). It is the discretization lemma behind their margin-based generalization bound for loss-based decoding (Theorem 3).
--
--   Let $\ell\ge2$ be the number of columns of the coding matrix, and let $\varepsilon>0$. Set
--   $$N=\Big\lceil\frac{\ln\ell}{2\varepsilon^2}\Big\rceil,\qquad \mathcal E_\varepsilon=\Big\{\frac{\ln\ell}{i\,\varepsilon}: i=1,\dots,N\Big\}.$$
--   For a row $M(r,\cdot)\in[-1,1]^{\ell}$ of the coding matrix, a vector $f(x,\cdot)\in[-1,1]^{\ell}$ of normalized real-valued predictions, and a scale $\eta>0$, the vote for label $r$ is
--   $$\nu(f,\eta,x,r)=-\frac1\eta\ln\Big(\frac1\ell\sum_{s=1}^{\ell}e^{-\eta M(r,s)f(x,s)}\Big).$$
--
--   **Statement.** For every $\eta>0$ there is an $\hat\eta\in\mathcal E_\varepsilon$ such that
--   $$\big|\nu(f,\eta,x,r)-\nu(f,\hat\eta,x,r)\big|\le\varepsilon$$
--   holds simultaneously for all rows $M(r,\cdot)$ and all prediction vectors $f(x,\cdot)$ with entries in $[-1,1]$.
--
--   In the paper, $f$ ranges over the convex hull $\mathrm{co}(\mathcal H)$ of $\{-1,+1\}$-valued base classifiers, so $|f(x,s)|\le1$, and $M\in\{-1,0,+1\}^{k\times\ell}$. The lemma replaces the continuous scale parameter $\eta$ by one of $N$ values. This lets the covering-number argument for the margin bound run over a finite family of scales.
--
--   **Formalization Note.** The element of $\mathcal E_\varepsilon$ is given by its index $i\in\{1,\dots,N\}$, with $\hat\eta=\ln\ell/(i\varepsilon)$. The row and the prediction vector are arbitrary functions $\{0,\dots,\ell-1\}\to\mathbb R$ bounded by $1$ in absolute value. Because the index is chosen before these vectors are quantified, the uniformity over $f$, $x$ and $r$ is part of the statement.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, Lemma 4, pp. 127-129 (set E_epsilon defined p. 127; Eq. (20) p. 128)

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_margin_vote_scale_discretization (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ ∧
      ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
        |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
          (-(1 / (Real.log ℓ / (i * ε))) * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-((Real.log ℓ / (i * ε)) * (Mr s * fx s)))))| ≤ ε := by sorry

end FoundationsML.MultiClass
