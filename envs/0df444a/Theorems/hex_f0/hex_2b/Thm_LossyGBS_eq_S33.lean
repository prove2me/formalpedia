-- Prove2me | Theorems.hex_f0.hex_2b.Thm_LossyGBS_eq_S33
-- name    : LossyGBS.eq_S33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:36.873788+00:00
-- url     : https://prove2.me/theorems/f02b9032-c138-54c6-b647-fef17ab89c80
-- title:
--   Eq. (S33) — nonuniform squeezing and loss: $\mathrm{TV}(P,Q_G)\le\min\{1,C_{3,0}(r_{\max})\eta_{\max}\sum_k\eta_k^2\}$
-- statement:
--   Let $N\le M$ and let $V$ be an isometry. Source $k$ has squeezing $r_k\ge0$ (with $r_k=0$ a vacuum source) and survival probability $\eta_k\in[0,1]$, so that
--   $$K_0=O\,\mathrm{diag}(\eta_kp_{r_k},-\eta_kd_{r_k})\,O^T .$$
--   Put $\eta_{\max}=\max_k\eta_k$, $r_{\max}=\max_kr_k$, $n_k=\sinh^2r_k$ and $b=\max_k\eta_k/(1-\eta_k)$.
--
--   1. If $0<\eta_{\max}<1$, Eq. (S13) still holds along every trajectory with $Y=K+be^{-t}P$:
--
--      1. $Y\succeq0$;
--      2. for every output $i$ with $\lambda_i>0$,
--   $$\operatorname{Tr}(Y^{-1}\Delta_i)\le2,\qquad 0\preceq\Delta_i\preceq2Y,$$
--   where all inverses act on $\operatorname{ran}P$;
--      3. $\sum_i\lambda_i\Delta_i=K^2$.
--   2. If $0<\eta_{\max}<1$, the initial budget is (Eq. (S32))
--   $$\Phi_0=\sum_k\big[\eta_k^3(8n_k^3+6n_k^2)+b\,\eta_k^2(4n_k^2+2n_k)\big].$$
--   3. If $\eta_{\max}\le1/10$,
--   $$\mathrm{TV}(P,Q_G)\le\min\Big\{1,C_{3,0}(r_{\max})\,\eta_{\max}\sum_k\eta_k^2\Big\}.$$
--   4. The same bound with $C_3(r_{\max})=\max\{C_{3,0}(r_{\max}),10^3\}$ holds for all $\eta_k\in[0,1]$.
--
--   The scalar shift gives $\eta_{\max}\sum_k\eta_k^2$ rather than $\sum_k\eta_k^3$.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: Q_G: stop with probability S_K(∞), else invert S_K(t) = ξ for ξ uniform on (S_K(∞), 1), flow, choose i ∝ λ_i, reset → samplerLaw: recursion on the number of clicks, next click at time t in output i with density S_K(t) λ_i(F_t K), then reset; output n after exactly |n| clicks; reason: −d/dt S_K(t) = S_K(t) ∑ᵢ λᵢ(F_t K) because ∑ᵢ Πᵢ = I, so the two descriptions give the same law of the counts
--   - reading: along every candidate trajectory (time t) → Reachable K₀ K t: finitely many no-click flow segments of any duration τ ≥ 0 and resets at outputs with λ_i > 0, starting from (K₀, 0); reason: these are exactly the states the sampler can visit, with the cumulative fictitious time
--   - encoding: Y⁻¹ with all inverses acting on ran P → restrictedInv P Y = (Y + (I − P))⁻¹ − (I − P); reason: for Y = PYP invertible on ran P this is the inverse of Y on ran P extended by 0 on ker P
--   - reading: source-dependent r_k, η_k; zero sources follow by continuity → r_k ≥ 0 with r_k = 0 a vacuum source; η_max, r_max, b as iSup over Fin N (0 when N = 0); reason: SM p. 6 includes zero sources; for N = 0 the state is vacuum and all bounds are trivial
--   - reading: The same trivial extension uses C3(r_max) outside this interval → clause 4: the bound with C₃(r_max) for all η_k ∈ [0, 1]; reason: the sentence following (S33)
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eqs. (S31)–(S33), SM pp. 5–6 (PDF 11–12), Sec. SIII A

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S33)** with **(S32)** (nonuniform squeezing and loss; arXiv:2610.06526v1, SM pp. 5–6,
PDF 11–12).  Let `N ≤ M`, `V` an isometry, source squeezings `r_k ≥ 0` (`r_k = 0`: vacuum) and
survival probabilities `η_k ∈ [0, 1]`; `K₀ = O diag(η_k p_{r_k}, −η_k d_{r_k}) Oᵀ`,
`η_max = max_k η_k`, `r_max = max_k r_k`, `b = max_k η_k/(1 − η_k)`.
1. If `0 < η_max < 1`, Eq. (S13) holds along every trajectory with `Y = K + b e^{−t} P`.
2. If `0 < η_max < 1`, `Φ₀ = ∑_k [η_k³(8n_k³ + 6n_k²) + bη_k²(4n_k² + 2n_k)]` (Eq. (S32)).
3. If `η_max ≤ 1/10`, `TV(P, Q_G) ≤ min{1, C_{3,0}(r_max) η_max ∑_k η_k²}` (Eq. (S33)).
4. For all `η_k ∈ [0, 1]`, `TV(P, Q_G) ≤ min{1, C₃(r_max) η_max ∑_k η_k²}` (the trivial
   extension outside `η_max ≤ 1/10`). -/
theorem eq_S33 (N M : ℕ) (hNM : N ≤ M) (V : Matrix (Fin M) (Fin N) ℂ) (hV : IsIsometry V)
    (r η : Fin N → ℝ) (hr : ∀ k, 0 ≤ r k) (hη0 : ∀ k, 0 ≤ η k) (hη1 : ∀ k, η k ≤ 1) :
    let ηmax := ⨆ k, η k
    let rmax := ⨆ k, r k
    let b := ⨆ k, η k / (1 - η k)
    (0 < ηmax → ηmax < 1 → ∀ (K : Cov M) (t : ℝ), Reachable (initialCovNU r η V) K t →
      let Y := shiftY V (b * Real.exp (-t)) K
      Y.PosSemidef ∧
      (∀ i : Fin M, 0 < rate K i →
        (restrictedInv (occProj V) Y * jump K i).trace ≤ 2 ∧
        (jump K i).PosSemidef ∧ ((2 : ℝ) • Y - jump K i).PosSemidef) ∧
      ∑ i, rate K i • jump K i = K * K) ∧
    (0 < ηmax → ηmax < 1 →
      phi V b (initialCovNU r η V) = ∑ k, (η k ^ 3 * (8 * n0 (r k) ^ 3 + 6 * n0 (r k) ^ 2) +
        b * η k ^ 2 * (4 * n0 (r k) ^ 2 + 2 * n0 (r k)))) ∧
    (ηmax ≤ 1 / 10 →
      tvDist (countLaw (gaussState (vacCov M + initialCovNU r η V)))
          (samplerLawReal (initialCovNU r η V)) ≤
        ENNReal.ofReal (min 1 (C30 rmax * ηmax * ∑ k, η k ^ 2))) ∧
    tvDist (countLaw (gaussState (vacCov M + initialCovNU r η V)))
        (samplerLawReal (initialCovNU r η V)) ≤
      ENNReal.ofReal (min 1 (C3 rmax * ηmax * ∑ k, η k ^ 2)) := by sorry

end LossyGBS
