-- Prove2me | Theorems.hex_df.hex_a0.Thm_SmoothEntropyHT_lemma_7
-- name    : SmoothEntropyHT.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:55.225786+00:00
-- url     : https://prove2.me/theorems/dfa00f52-a50f-5203-abd2-ea8f3c268b4d
-- title:
--   Lemma 7 — joint quasi-convexity of $D^\varepsilon_{\max}$
-- statement:
--   For every $0\le\varepsilon\le1$, finitely many states $\rho_i,\sigma_i$ and weights $\gamma_i>0$ with $\sum_i\gamma_i=1$,
--   $$D^\varepsilon_{\max}\Big(\sum_i\gamma_i\rho_i\Big\|\sum_i\gamma_i\sigma_i\Big)\le\max_iD^\varepsilon_{\max}(\rho_i\|\sigma_i)\qquad(8).$$
--
--   Differences from the source:
--   - encoding: finitely many indices i → a finite type ι; reason: the same finite index sets
--   - encoding: max_i → iSup over ι in EReal; reason: finite nonempty index set (the weights sum to 1), so the supremum is the maximum
--   - encoding: min in Definition 2 (D^eps_max) → infimum (sInf / iInf); reason: the paper's minimum is attained (compactness), so the infimum is the same number
--   - encoding: D^eps_max with values in [-inf, +inf] (log 0 = -inf, +inf off support) → D^eps_max valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 7, p. 5

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 7, Eq. (8), p. 5: joint quasi-convexity of the smooth max-relative entropy. For
`0 ≤ ε ≤ 1`, finitely many states `ρ_i, σ_i` and weights `γ_i > 0` with `Σ_i γ_i = 1`,
`D^ε_max(Σ_i γ_i ρ_i ‖ Σ_i γ_i σ_i) ≤ max_i D^ε_max(ρ_i‖σ_i)`. -/
theorem lemma_7 {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (hγ1 : ∑ i, γ i = 1)
    (ρ σ : ι → Matrix d d ℂ) (hρ : ∀ i, IsDensity (ρ i)) (hσ : ∀ i, IsDensity (σ i)) :
    Dsmooth ε (∑ i, ((γ i : ℝ) : ℂ) • ρ i) (∑ i, ((γ i : ℝ) : ℂ) • σ i)
      ≤ ⨆ i, Dsmooth ε (ρ i) (σ i) := by sorry

end SmoothEntropyHT
