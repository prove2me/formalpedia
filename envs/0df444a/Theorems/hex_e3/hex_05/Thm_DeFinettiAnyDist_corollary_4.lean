-- Prove2me | Theorems.hex_e3.hex_05.Thm_DeFinettiAnyDist_corollary_4
-- name    : DeFinettiAnyDist.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:22.405118+00:00
-- url     : https://prove2.me/theorems/e305f752-10c8-565a-a6e6-6ec0f44620b6
-- title:
--   Corollary 4 — diamond-norm exponential de Finetti for channels
-- statement:
--   **Corollary 4 (Diamond-norm exponential de Finetti).** Under the assumptions of Theorem 3 ($1\le r\le k\le n$, $d_A,d_B\ge1$, $\mathcal N^{(n)}\in\mathrm{CPTP}(A^n,B^n)$ permutation-covariant (60) and no-signalling (61), reduced channel (59)), there are a probability measure $\nu_{nkr}$ on $\mathrm{CPTP}(A,B)$ and channels $\mathcal E^{(k,r)}_\Phi\in\mathrm{CPTP}(A^k,B^k)$, $\binom kr$-almost-iid along $\Phi$, with
--   $$\Big\|\operatorname{Tr}_{n-k}\mathcal N^{(n)}-\int\mathcal E^{(k,r)}_\Phi\,d\nu_{nkr}(\Phi)\Big\|_\diamond\le8(n+1)^{(3d_A^2d_B^2-2)/2}\exp\Big[-\frac{r+1}2\ln\Big(\frac{nr^2}{2d_A^4k^3}\Big)\Big].\qquad(182)$$
--   The statement covers every $d_A\ge1$, including $d_A=1$.
--
--   Differences from the source:
--   - encoding: CPTP(A, B), measure on CPTP(A, B), ∫ Φ^{⊗k} dν(Φ) → the published `MatrixMap` with `IsCompletelyPositive ∧ IsTracePreserving`; the Borel structure induced by the Choi matrix; `mixMap` defined on matrix units with `MapIntegrable`; reason: a linear map is determined by its values on matrix units, and the Choi map is a linear bijection, so this is the Borel structure of the finite-dimensional topology and the Bochner integral of the maps
--   - encoding: ‖Λ‖_⋄ ≤ c → `DiamondLE Λ c`: ‖(Λ ⊗ id_{A^k})(ρ)‖_1 ≤ c for every state ρ on A^k ⊗ A^k; reason: for Hermiticity-preserving Λ (a difference of CP maps) the diamond norm is the supremum of ‖(Λ⊗id)(ρ)‖_1 over states with a reference of the input dimension; no factor ½ (the paper uses that the distance of two channels is at most 2)
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: the exponent (3d_A²d_B² − 2)/2 and ln → a real exponent (`Real.rpow`) and `Real.log`; reason: ℕ division would truncate; r, k ≥ 1 keep the logarithm's argument positive
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Corollary 4, p. 39

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Corollary 4** (Diamond-norm exponential de Finetti; arXiv:2609.40343v1, Corollary 4, p. 39).
Under the assumptions of Theorem 3 (`1 ≤ r ≤ k ≤ n`, `𝒩^{(n)}` permutation-covariant and
no-signalling), there are a probability measure `ν_{nkr}` on `CPTP(A, B)` and channels
`ℰ^{(k,r)}_Φ`, `(k r)`-almost-iid along `Φ`, with
`‖Tr_{n-k} 𝒩^{(n)} - ∫ ℰ^{(k,r)}_Φ dν_{nkr}(Φ)‖_⋄ ≤
  8(n + 1)^{(3d_A²d_B² - 2)/2} exp[-((r + 1)/2) ln(n r²/(2 d_A⁴ k³))]` (182). -/
theorem corollary_4 (dA dB n k r : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hkn : k ≤ n) (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) (hns : IsNoSignalling N) :
    ∃ (ν : Measure (Channel (Fin dA) (Fin dB)))
      (ℰ : Channel (Fin dA) (Fin dB) → MatrixMap (Fin k → Fin dA) (Fin k → Fin dB) ℂ),
      IsProbabilityMeasure ν ∧
      (∀ Φ : Channel (Fin dA) (Fin dB), IsChannel (ℰ Φ) ∧ IsAlmostIIDChannel k r Φ.1 (ℰ Φ)) ∧
      MapIntegrable ν ℰ ∧
      DiamondLE (reducedChannel hkn N - mixMap ν ℰ)
        (8 * ((n : ℝ) + 1) ^ ((3 * (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 2) / 2) *
          Real.exp (-(((r : ℝ) + 1) / 2) *
            Real.log ((n : ℝ) * (r : ℝ) ^ 2 / (2 * (dA : ℝ) ^ 4 * (k : ℝ) ^ 3)))) := by sorry

end DeFinettiAnyDist
