-- Prove2me | Theorems.hex_e5.hex_9e.Thm_DaviesMFHeis_lemma_D_10
-- name    : DaviesMFHeis.lemma_D_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:02.21956+00:00
-- url     : https://prove2.me/theorems/e59edfa5-2052-5ac7-9b15-c693963a38f7
-- title:
--   Lemma D.10 — $|f'_\beta|\ge\frac12|f''_\beta(0)|n^{-1/2}$ on $R^{(2)}_{\rm Left}$ for large $n$ ($\beta>2$)
-- statement:
--   **Lemma D.10.** Let $\beta>2$, $x_{\rm infl}=\sqrt{1-2/\beta}$ the zero of $f''_\beta$ in $[0,1)$, and $R^{(2)}_{\rm Left}=[n^{-1/2},x_{\rm infl}]$. There is $N$ such that for every $n\ge N$ and every $x\in R^{(2)}_{\rm Left}$,
--
--   $$|f'_\beta(x)|\ \ge\ \tfrac12\,|f''_\beta(0)|\,n^{-1/2}.$$
--
--   Differences from the source:
--   - reading: 'If x ∈ R^(2)_Left, then for all n sufficiently large …' (β implicit) → for every β > 2 there is N such that for all n ≥ N and all x ∈ R^(2)_Left; reason: R^(2)_Left and x_infl are defined only for β > 2 (Section D.2.3); N is chosen after β and works for every x
--   - encoding: x_infl := the unique point with f''_β(x_infl) = 0 → x_infl = √(1 − 2/β); reason: f''_β(x) = −β/2 + (1 − x²)^{−1} (Eq. (D.72)) vanishes on [0,1) exactly there
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma D.10, p. 45

import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Set

namespace DaviesMFHeis

/-- **Lemma D.10** (p. 45). For `β > 2` (where `R^(2)_Left` is defined) there is `N` such that for all
`n ≥ N` and `x ∈ R^(2)_Left = [n^{−1/2}, x_infl]`: `|f'_β(x)| ≥ ½ |f''_β(0)| n^{−1/2}`. -/
theorem lemma_D_10 (β : ℝ) (hβ : 2 < β) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ RLeft2 β n,
      1 / 2 * |iteratedDeriv 2 (fBeta β) 0| * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        |deriv (fBeta β) x| := by sorry

end DaviesMFHeis
