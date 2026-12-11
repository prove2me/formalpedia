-- Prove2me | Theorems.hex_eb.hex_2b.Thm_MarkovGap_matGap_ge_of_paths
-- name    : MarkovGap.matGap_ge_of_paths
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T03:13:57.026553+00:00
-- url     : https://prove2.me/theorems/eb2b6b67-2ca2-5c3a-b15f-9ea8564a69d8
-- title:
--   Canonical-path (Poincaré) lower bound on the spectral gap of a reversible Markov generator
-- statement:
--   Let $\kappa$ be a finite state space and $L=(L_{ij})$ the generator of a continuous-time Markov chain on $\kappa$ that is reversible with respect to a probability vector $\pi$. That is, $L$ is real (stored as a complex matrix with vanishing imaginary parts) with
--
--   $$L_{ij}\ge0\ (i\ne j),\qquad\sum_jL_{ij}=0,\qquad \pi_i>0,\qquad\sum_i\pi_i=1,\qquad \pi_iL_{ij}=\pi_jL_{ji}.$$
--
--   Let $D\in\mathbb N$ and $w>0$. Suppose every ordered pair of states $i,j$ is joined by a path $i=\eta_0,\eta_1,\dots,\eta_\ell=j$ with $\ell\le D$ whose steps all carry edge weight $\pi_{\eta_t}L_{\eta_t\eta_{t+1}}\ge w$. Then the spectral gap of $L$ (the smallest non-zero eigenvalue of $-L$, `DaviesMFHeis.matGap`) satisfies
--
--   $$\mathrm{gap}(L)\ \ge\ \frac{w}{D^2}.$$
--
--   (For $D=0$ the right-hand side is read as $0$.) This is a crude form of the canonical-path method of Diaconis–Stroock and Sinclair, the standard tool for lower bounds on spectral gaps. Combined with a polynomial bound on the diameter and an exponential lower bound on the edge weights, it gives the bound $\mathrm{gap}\ge e^{-Cn}$ of Lemma D.6 in Escobar–Lin–Ragone–Stubbs.
-- source:
--   Standard canonical-path / Poincaré inequality: P. Diaconis, D. Stroock, Geometric bounds for eigenvalues of Markov chains, Ann. Appl. Probab. 1 (1991), Proposition 1; cf. Levin–Peres–Wilmer, Markov Chains and Mixing Times (2nd ed.), Theorem 13.20. Used for Lemma D.6 of Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2, p. 35.

import Mathlib
import Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies

open Matrix

namespace MarkovGap

theorem matGap_ge_of_paths {κ : Type} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ κ ℂ) (π : κ → ℝ)
    (hreal : ∀ i j, (L i j).im = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ (L i j).re)
    (hrow : ∀ i, ∑ j, L i j = 0)
    (hpos : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * (L i j).re = π j * (L j i).re)
    (D : ℕ) (w : ℝ) (hw : 0 < w)
    (hpath : ∀ i j, ∃ ℓ ≤ D, ∃ η : ℕ → κ, η 0 = i ∧ η ℓ = j ∧
      ∀ t < ℓ, w ≤ π (η t) * (L (η t) (η (t + 1))).re) :
    ((w / (D : ℝ) ^ 2 : ℝ) : EReal) ≤ DaviesMFHeis.matGap L := by sorry

end MarkovGap
