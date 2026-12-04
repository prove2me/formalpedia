-- Prove2me | Theorems.hex_26.hex_af.Thm_Nonadditivity_smRowAdmissibleSeparation_bits
-- name    : Nonadditivity.smRowAdmissibleSeparation_bits
-- status  : Open
-- author  : @JWang226
-- created : 2026-12-03T18:34:10.06869+00:00
-- url     : https://prove2.me/theorems/26af52c9-7e14-5f31-91c7-0be48c2dbe40
-- title:
--   A uniform positive gap for the same pair at all blocklengths
-- statement:
--   Fix a prime $p$ with $\ln p\geq 10^8$. A single $\delta>0$ works for every sufficiently large even dimension and every admissible alternating form there. Each such form gives one pair satisfying the rates in bits for every pair of separate blocklengths. For every $\varepsilon>0$, the fraction of admissible forms at sufficiently large even dimensions is at least $1-p/(p^2-1)-\varepsilon$.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/verification/SMSeparationBitsChallenge.lean

import Definitions.hex_4f.hex_c8.Def_CapacityGap_FrozenAdmissibilityModel
open SMBitsReference Finset
open scoped Classical

theorem Nonadditivity.smRowAdmissibleSeparation_bits (p : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1 - (p : ℝ)/((p : ℝ)^2-1) - tolerance ≤
        ((univ.filter fun J : Forms p (2*k) => admissible J (maxCandidates p)).card : ℝ) /
          Fintype.card (Forms p (2*k))) ∧
      ∀ J : Forms p (2*k), admissible J (maxCandidates p) → physicalRates p (2*k) δ J := by sorry
