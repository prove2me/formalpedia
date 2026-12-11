-- Prove2me | Theorems.hex_f6.hex_56.Thm_MarkovGap_matGap_ge_of_center_paths
-- name    : MarkovGap.matGap_ge_of_center_paths
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T03:23:35.257568+00:00
-- url     : https://prove2.me/theorems/f656c340-2898-54db-8f1c-574f6da244bf
-- title:
--   Spectral-gap lower bound from paths to a centre with controlled stationary weight
-- statement:
--   Let $L$ be the real generator of a continuous-time Markov chain on a finite set $\kappa$ that is reversible with respect to a probability vector $\pi$:
--
--   $$L_{ij}\ge0\ (i\ne j),\qquad\sum_jL_{ij}=0,\qquad \pi_i>0,\qquad\sum_i\pi_i=1,\qquad\pi_iL_{ij}=\pi_jL_{ji}$$
--
--   (stored as a complex matrix with vanishing imaginary parts). Fix a state $m$ (a "centre") and constants $D\in\mathbb N$, $R>0$, $r>0$. Suppose every state $x$ is joined to $m$ by a path $x=\eta_0,\dots,\eta_\ell=m$ with $\ell\le D$ such that at every step
--
--   $$\pi(x)\le R\,\pi(\eta_t)\qquad\text{and}\qquad L_{\eta_t\eta_{t+1}}\ge r .$$
--
--   That is, the path never enters states much less likely than its starting point, and every transition used has rate at least $r$. Then the spectral gap of $L$ (the smallest non-zero eigenvalue of $-L$) satisfies
--
--   $$\mathrm{gap}(L)\ \ge\ \frac{r}{2R\,|\kappa|\,D^2}.$$
--
--   This is the canonical-path (Poincaré) method with all paths routed to the bottom of a single well. It gives polynomial lower bounds on spectral gaps of metastability-free (one-well) chains, as in Theorem D.9 of Escobar–Lin–Ragone–Stubbs.
-- source:
--   Canonical-path method: Diaconis–Stroock, Geometric bounds for eigenvalues of Markov chains, Ann. Appl. Probab. 1 (1991); Sinclair, Improved bounds for mixing rates of Markov chains and multicommodity flow (1992). Used in the proof of Theorem D.9 of Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2, p. 38.

import Mathlib
import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies

open Matrix

namespace MarkovGap

theorem matGap_ge_of_center_paths {κ : Type} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℂ) (π : κ → ℝ)
    (hreal : ∀ i j, (L i j).im = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ (L i j).re)
    (hrow : ∀ i, ∑ j, L i j = 0)
    (hpos : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * (L i j).re = π j * (L j i).re)
    (m : κ) (D : ℕ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hpath : ∀ x, ∃ ℓ ≤ D, ∃ η : ℕ → κ, η 0 = x ∧ η ℓ = m ∧
      ∀ t < ℓ, π x ≤ R * π (η t) ∧ r ≤ (L (η t) (η (t + 1))).re) :
    ((r / (2 * R * (Fintype.card κ : ℝ) * (D : ℝ) ^ 2) : ℝ) : EReal) ≤
      DaviesMFHeis.matGap L := by sorry

end MarkovGap
