-- Prove2me | Theorems.hex_fe.hex_0b.Thm_BoundedPrimeGap_zhang_S2_lower_bound
-- name    : BoundedPrimeGap.zhang_S2_lower_bound
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T07:25:04.281497+00:00
-- url     : https://prove2.me/theorems/fe0b389f-a03b-57b4-8133-5716de0e6e07
-- title:
--   S2 lower bound (5.6)
-- statement:
--   For the same sieve data, $\tfrac{722}{181}\tfrac{k_0}{k_0+2l_0+1}(1-\kappa_2)M\le\sum_{x<n\le2x}(\sum_i\theta(n+h_i))\lambda(n)^2$ eventually. A direct reduction to the S2 deviation leaf via $|A-cM|\le\kappa_2 cM$.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eq. (5.6).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter

namespace BoundedPrimeGap

theorem zhang_S2_lower_bound {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (R : ℕ) (lam : (Fin 3500000 → ℕ) → ℝ)
    (C κ2 : ℝ) (hC : 0 < C) (hκ2nonneg : 0 ≤ κ2) :
    ∀ᶠ x : ℕ in atTop,
      (722 : ℝ) / 181 * (3500000 : ℝ) / 3500361 * (1 - κ2) * zhangMainTerm x C
        ≤ (∑ n ∈ Finset.Ioc x (2 * x),
            (∑ i : Fin 3500000,
              if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
              (zhangW h R lam n) ^ 2) := by
  sorry

end BoundedPrimeGap
