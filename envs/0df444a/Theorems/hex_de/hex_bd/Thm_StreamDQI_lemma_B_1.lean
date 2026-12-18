-- Prove2me | Theorems.hex_de.hex_bd.Thm_StreamDQI_lemma_B_1
-- name    : StreamDQI.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:40.59843+00:00
-- url     : https://prove2.me/theorems/debd3826-a712-5de4-9d4a-0ad10e1d1f12
-- title:
--   Lemma B.1 (p. 36): random HOPI instances are satisfiable: Pr[OPT < n] ≤ (q^K ρ^n)^{-1}
-- statement:
--   Under the hard distribution $\mu$ (independent uniform lists of size $(|\Sigma|-1)/2$), with $n=q-1$, $K=\ell n/2$, $\rho=(1-q^{-\ell})/2$:
--   1. for every prime $q\ge3$ and $\ell\ge1$, $\Pr[\mathrm{OPT}<n]\le(q^K\rho^n)^{-1}$;
--   2. $(q^K\rho^n)^{-1}=e^{-\Omega(n\ell\log q)}$: there are an absolute $c>0$ and $q_0$ with $(q^K\rho^n)^{-1}\le\exp(-c\,n\ell\ln q)$ for every prime $q\ge q_0$ and every $\ell\ge1$.
--
--   Differences from the source:
--   - reading: (q^K ρ^n)^{-1} = e^{-Ω(nℓ log q)} for every prime q ≥ 3 → the exponential bound for primes q ≥ q₀ (existential q₀, absolute c), the first inequality for every prime q ≥ 3; reason: the equality is asymptotic: at q = 3, ℓ = 1 the base q^{ℓ/2}(1 − q^{−ℓ})/2 ≈ 0.577 < 1, so (q^Kρ^n)^{−1} = 3^{-1}·9 = 3 > 1 and no bound e^{−c nℓ ln q} < 1 holds; for q ≥ 81 the base is ≥ q^{ℓ/4} (c = 1/4); Ω hides an absolute constant (Section 1.1)
-- source:
--   arXiv:2610.01902v2, Lemma B.1, p. 36

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma B.1** (arXiv:2610.01902v2, p. 36). Under the hard input distribution `µ` (the lists
`S_i` independent and uniform among the subsets of `Σ = 𝔽_q^ℓ` of size `(|Σ| − 1)/2`), with
`n = q − 1`, `K = ℓ n / 2` and `ρ = (1 − q^{−ℓ})/2`:
`Pr[OPT < n] ≤ (q^K ρ^n)^{−1}` for every prime `q ≥ 3` and `ℓ ≥ 1`; and
`(q^K ρ^n)^{−1} = e^{−Ω(n ℓ log q)}`, read as: there are an absolute `c > 0` and `q₀` with
`(q^K ρ^n)^{−1} ≤ exp(−c n ℓ ln q)` for every prime `q ≥ q₀` and every `ℓ ≥ 1`. -/
theorem lemma_B_1 :
    (∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      muProb q ℓ (fun S => OPT S < q - 1) ≤
        (((q : ℝ) ^ Kdim q ℓ) * rhoL q ℓ ^ (q - 1))⁻¹) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ (q ℓ : ℕ) [Fact q.Prime], q₀ ≤ q → 1 ≤ ℓ →
      (((q : ℝ) ^ Kdim q ℓ) * rhoL q ℓ ^ (q - 1))⁻¹ ≤
        Real.exp (-(c * ((q : ℝ) - 1) * (ℓ : ℝ) * Real.log q))) := by sorry

end StreamDQI
