-- Prove2me | Theorems.hex_f5.hex_4a.Thm_DynThreshRD_variance_discount_bound
-- name    : DynThreshRD.variance_discount_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:41.739502+00:00
-- url     : https://prove2.me/theorems/f54ac69c-ca08-5aaf-b187-ae7d3374e061
-- title:
--   Lemma D.2 (corrected: kernel not identically zero on [0,1]) — discount-uniform bounds on the asymptotic variance
-- statement:
--   There is a constant C depending only on the moment bound M, the density bounds f_lo ≤ f_hi and the kernel K (not on γ, T, the model or the cutoff) such that, whenever Assumptions 1-6 hold, E_{π_c}[Y_{t+j}^2 | S_t, Z_t = c, A_t = a] ≤ M a.s. for all t, j ≥ 0 and a = 0, 1, and 0 < f_lo ≤ f_t(c|S_t) ≤ f_hi a.s. for all t, the variances of Theorem 5 satisfy |V_YY|, |V_AA|, |V_YA| ≤ C C_2(γ, T) and |V_RD| ≤ C C_2(γ, T)(1 + |τ_RD|)^2/(Δμ_A(c))^2 (D.1), where C_1(γ, T) = ∑_{t=0}^T γ^t and C_2(γ, T) = ∑_t γ^{2t} C_1(γ, T - t)^2/C_1(γ, T)^2. If moreover, for a.e. s_t and all t, Q^A_{c,t}(s_t,c,1) - Q^A_{c,t}(s_t,c,0) ≥ q > 0 and |Q^Y_{c,t}(s_t,c,1) - Q^Y_{c,t}(s_t,c,0)| ≤ L(Q^A_{c,t}(s_t,c,1) - Q^A_{c,t}(s_t,c,0)), then |V_RD| ≤ C' C_2(γ, T) with C' depending only on (M, f_lo, f_hi, K, q, L).
--
--   Differences from the source:
--   - encoding: the g-formula (3) for a horizon T with policy-independent kernels P[Z_t | S_t] and P[Y_t | S_t, Z_t, A_t]; Z_t in R ∪ {-∞}, A_t = 1{Z_t >= c} → a Model with Markov kernels kZ t, kY t for every t in ℕ (kY defined for both actions), the trajectory law law M c' of every threshold policy built from the same kernels by the Ionescu-Tulcea theorem on ℕ → Obs; Z_t is an EReal with no mass at ⊤ (⊥ = -∞), A_t a Bool; for finite T the kernels after T are an arbitrary extension on which no quantity in the statement depends; reason: one encoding for both horizons; every finite-horizon model extends, and the infinite-horizon law is the paper's T = ∞ model
--   - encoding: Q^R_{c,t}(s,z,a) and other conditional moments given (S_t = s, Z_t = z, A_t = a), and E_{π_c'}[· | S_t = s] → computed from the kernels: the time-t observation (z, a, Y_t ~ P[Y_t | s, z, a]) is imposed and π_c governs later periods (forcedLaw); E[· | S_t = s] is the Ionescu-Tulcea continuation from s (contLaw); defined at every history and at both actions; reason: under π_c the event A_t ≠ 1{Z_t >= c} is null, so the off-policy Q-value is the kernel continuation value (the paper's g-formula reading)
--   - reading: conditional on S_t and Z_t > -∞, Z_t has a density f*_t(·|S_t), continuous at c almost surely; f_t := f*_t P(Z_t > -∞ | S_t) → f t s is a density of the restriction to ℝ of P[Z_t ∈ · | S_t = s] for every period t <= T and every history s (so f_t = f*_t P(Z_t > -∞ | s), the sub-probability density), and f t (S_t) is continuous at c for almost every history under π_c; reason: the suprema over all histories s_t in (8) and the use of f_t at histories reached under other cutoffs c' require f_t(·|s) at every history; the paper writes f_t(·|s) as a function of s throughout
--   - encoding: conditions stated for all t >= 0 → conditions stated for every period t <= T (all t when T = ∞); reason: periods after a finite horizon do not exist in the source model; in the Lean model they are an irrelevant extension
--   - correction: Assumption 5 (i): the kernel K is continuous, supported on [-1, 1], and not identically zero → K continuous, nonnegative, supported on [-1, 1], and not identically zero on [0, 1]; reason: K enters only through K(|Z - c|/h); a K vanishing on [0, 1] but not on [-1, 0) (e.g. a tent supported on [-1, -1/2]) gives all weights zero, so the regression (11) is degenerate, tauhat_RD is 0/0 and kappa_j = 0 makes xi_1, xi_2 undefined, and the result fails; the proofs use kappa_0 > 0 and kappa_0 kappa_2 - kappa_1^2 > 0 (pp. 40-41); excluded cases: K with K(|u|) = 0 for all u
--   - reading: Γ^R_t inside the population conditional moments m^R_{2,t}, the cross-moments of Assumption 6 and V_GH → the full future sum ∑_{j=0}^{T-t} γ^j R_{t+j} (retFrom), with m^R_{2,t} taken in [0, ∞] (continuity at c in the topology of [0, ∞]); reason: these population quantities are not indexed by n; the proof of Lemma C.1 (p. 38) uses Γ^R_{t,∞} with Q^R_{c,t} = E[Γ^R_{t,∞} | S_t, Z_t, A_t]; the [0, ∞]-valued moment has no junk value
--   - encoding: Assumption 6: second derivatives 'in [c - η, c + η]' and envelopes; the η of Assumption 6 and of Assumption 5 → differentiability of the function and of its within-interval derivative on Icc (c - η) (c + η) (one-sided at the end points), envelopes for the within-interval second derivatives; Assumptions 5 and 6 each with their own η and Assumption 6 using Assumption 5's envelopes B_{f,t}, B_{m2,t}; summability conditions as [0, ∞]-valued sums; reason: a single η is obtained by taking the smaller one; the [0, ∞]-valued sums carry no junk value
--   - encoding: weights K(|Z_{i,t} - c|/h) and regressors Z_{i,t} - c → weight 0 at Z_{i,t} = -∞ (kw), regressor (Z_{i,t}).toReal - c; reason: K is supported on [-1, 1], so K(∞) = 0; the regressor is multiplied by a zero weight at Z = -∞
--   - generalization: the causal parameter tau_RD defined in (6), a ratio of cutoff derivatives → the identified ratio (9), ratio9 = gradSum Y / gradSum A, without the integrability conditions (8); reason: (6) presupposes the cutoff derivatives, which this result does not assume; the proofs target the ratio (9) (pp. 32-33, (B.13)); under (8) Theorem 3 gives (6) = (9), so the statement specializes to the source's
--   - reading: V_YY = O(C_2(γ, T)) etc., 'where the constants do not depend on γ' → ∀ M f_lo f_hi K, ∃ C, ∀ T γ (model, cutoff, density): |V| ≤ C C_2(γ, T) (and ∀ … q L, ∃ C', … for the last claim); reason: the proof's constants depend only on (M, f_lo, f_hi) and the kernel (and q, L); the constant is placed before γ, T and the model, so it is uniform as Lemma D.3's regimes require
--   - encoding: 'in addition to the conditions of Theorem 5' → Assumptions 1-6 and the discount convention; the bandwidth and observed-horizon conditions of Theorem 5 are omitted; reason: V_GH and V_RD are population quantities that do not involve h_n or T_n, and such sequences always exist
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma D.2, p. 62

import Definitions.hex_3a.hex_1f.Def_DynThreshRD_Regularity
import Definitions.hex_80.hex_6b.Def_DynThreshRD_DiscountConstants

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Lemma D.2, Ghosh and Wager, arXiv:2512.15244v2, pp. 62-63: there is a constant depending
only on the moment bound `M`, the density bounds `f_lo, f_hi` and the kernel `K` (not on `γ`,
`T` or the model) such that, under the conditions of Theorem 5 together with (i) bounded
conditional second moments of future outcomes at the threshold and (ii)
`0 < f_lo ≤ f_t(c|S_t) ≤ f_hi`, `|V_YY|, |V_AA|, |V_YA| ≤ C C_2(γ, T)` and
`|V_RD| ≤ C C_2(γ, T) (1 + |τ_RD|)^2 / (Δμ_A(c))^2` (D.1); and, if moreover
`Q^A`-jumps are at least `q > 0` and `|Q^Y`-jumps`| ≤ L · Q^A`-jumps, a constant depending also on
`q, L` gives `|V_RD| ≤ C C_2(γ, T)`. -/
theorem variance_discount_bound :
    (∀ (Mb flo fhi : ℝ) (K : ℝ → ℝ), ∃ C : ℝ, ∀ (M : Model) (T : ℕ∞) (γ c : ℝ)
        (f : (t : ℕ) → PHist t → ℝ → ℝ),
        DiscountOK T γ → Assumption3 M T γ c f → Assumption4 M T γ c f →
        Assumptions56 M T γ c f K → 0 < Mb → 0 < flo → flo ≤ fhi →
        BoundedFutureMoments M T c Mb → DensityBoundsAt M T c f flo fhi →
        |VGH M T γ c f K .Y .Y| ≤ C * C2 γ T ∧ |VGH M T γ c f K .A .A| ≤ C * C2 γ T ∧
        |VGH M T γ c f K .Y .A| ≤ C * C2 γ T ∧
        |VRD M T γ c f K| ≤
          C * C2 γ T * (1 + |ratio9 M T γ c f|) ^ 2 / dmu M T γ c f .A c ^ 2) ∧
    (∀ (Mb flo fhi : ℝ) (K : ℝ → ℝ) (q L : ℝ), ∃ C : ℝ, ∀ (M : Model) (T : ℕ∞) (γ c : ℝ)
        (f : (t : ℕ) → PHist t → ℝ → ℝ),
        DiscountOK T γ → Assumption3 M T γ c f → Assumption4 M T γ c f →
        Assumptions56 M T γ c f K → 0 < Mb → 0 < flo → flo ≤ fhi →
        BoundedFutureMoments M T c Mb → DensityBoundsAt M T c f flo fhi →
        0 < q → JumpBounds M T γ c q L →
        |VRD M T γ c f K| ≤ C * C2 γ T) := by sorry

end DynThreshRD
