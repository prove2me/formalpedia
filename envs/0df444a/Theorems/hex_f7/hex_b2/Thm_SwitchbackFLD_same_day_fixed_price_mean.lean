-- Prove2me | Theorems.hex_f7.hex_b2.Thm_SwitchbackFLD_same_day_fixed_price_mean
-- name    : SwitchbackFLD.same_day_fixed_price_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:06:47.935085+00:00
-- url     : https://prove2.me/theorems/f7b2a429-4df7-55c3-8c30-1ff42b27ec0f
-- title:
--   Fixed-price limit of normalized same-day sales with homogeneous patience
-- statement:
--   Consider a switchback with a finite descending price grid $S$ and positive design probabilities $q$. Suppose the buyer population has common patience $\gamma$, satisfies the bounded-patience and average-demand assumptions, and has bounded values. For each level $i$ let $z_i=S_i+B(S_i)$ be its perpetual purchase threshold. Then
--   $$
--   \lim_{\delta\downarrow0}\mathbb E_\delta[N^{(i)}]=D(z_i).
--   $$
--
--   This identifies the long-horizon contribution of each price to a same-day demand estimator before taking the small-gap limit.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.2, p. 36 (34) and Appendix D.1, p. 38, fixed-price limits.

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD Filter Topology MeasureTheory

theorem SwitchbackFLD.same_day_fixed_price_mean {K : ℕ} (S q : Fin (K+1) → ℝ) (V pbar Γ γ : ℝ) (P : Population)
    (hP : IsModel V P) (hA : Assumption1 Γ P) (hγ : ∀ ω, P.pat ω = γ) (hD : Assumption2 P)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ pbar) (hanti : StrictAnti S) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (i : Fin (K+1)) :
    Tendsto (fun d => swExp q d (fun T ι => Nagg S q d P T ι i)) (𝓝[>] 0)
      (𝓝 (avgDemand P (S i + optionValue S q γ (S i)))) := by sorry
