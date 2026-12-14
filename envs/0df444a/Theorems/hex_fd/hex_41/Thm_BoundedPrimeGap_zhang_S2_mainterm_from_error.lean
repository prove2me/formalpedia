-- Prove2me | Theorems.hex_fd.hex_41.Thm_BoundedPrimeGap_zhang_S2_mainterm_from_error
-- name    : BoundedPrimeGap.zhang_S2_mainterm_from_error
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T13:26:33.239221+00:00
-- url     : https://prove2.me/theorems/fd41becd-16db-5b8a-af17-fc93d64e4950
-- title:
--   Zhang §5: S2 main term T2* and the deviation bound
-- statement:
--   Zhang (2014), §5 (5.2)--(5.6). Expanding the Selberg weight gives $S_2=k_0T_2x+E$, with $E$ the §2.7 error. The main term $T_2$ is compared to $T_2^*=C(2l_0+2,l_0+1)/(k_0+2l_0+1)!\,S(\log D)^{k_0+2l_0+1}$. After absorbing the singular series $S$ and the factor $k_0/(k_0+2l_0+1)$ into the common main term $M=Cx(\log x)^{k_0+2l_0+1}$, and setting $c_2=(722/181)\cdot3500000/3500361$, theorem 2 with $A=k_0+2l_0+2$ makes $E$ negligible, giving $|S_2-c_2M|\le\kappa_2 c_2M$. The node takes the theorem-2 estimate as an explicit argument.
--
--   Matches Zhang (2014), §5 (5.2)--(5.8).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhang_S2_mainterm_from_error
    {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (hT2 : ∀ A : ℝ, ∃ C_T2 : ℝ, 0 < C_T2 ∧
      ∀ᶠ x : ℕ in atTop,
        zhangError x h ≤ C_T2 * (x : ℝ) / (Real.log x) ^ A)
    (R : ℕ) (lam : (Fin 3500000 → ℕ) → ℝ)
    (C κ2 : ℝ) (hC : 0 < C) (hκ2nonneg : 0 ≤ κ2) :
    ∀ᶠ x : ℕ in atTop,
      |(∑ n ∈ Finset.Ioc x (2 * x),
        (∑ i : Fin 3500000,
          if (n + h i).Prime then Real.log (n + h i : ℝ) else 0) *
          (zhangW h R lam n) ^ 2) -
          (((722 : ℝ) / 181) * (3500000 : ℝ) / 3500361) * zhangMainTerm x C|
        ≤ κ2 * ((((722 : ℝ) / 181) * (3500000 : ℝ) / 3500361) * zhangMainTerm x C) := by
  sorry
