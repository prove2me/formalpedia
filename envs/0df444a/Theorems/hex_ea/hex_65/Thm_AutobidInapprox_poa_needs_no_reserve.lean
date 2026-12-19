-- Prove2me | Theorems.hex_ea.hex_65.Thm_AutobidInapprox_poa_needs_no_reserve
-- name    : AutobidInapprox.poa_needs_no_reserve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:43:43.62553+00:00
-- url     : https://prove2.me/theorems/ea65a9e4-ec97-5f27-a474-3fdd0ba8b314
-- title:
--   Proposition 2.6 fails with reserve prices: an instance whose equilibria all have welfare $0$
-- statement:
--   Proposition 2.6 bounds the price of anarchy of autobidding equilibria by $2$ for instances without reserve prices. This theorem shows that the absence of reserve prices cannot be dropped.
--
--   Consider one autobidder and one item of value $1$, with multiplier cap $M=1$, item reserve price $2$, and no signals. Then:
--
--   1. the instance is valid: values are nonnegative, $M\ge1$, and reserves and signals are nonnegative;
--   2. it has an autobidding equilibrium (Definition 2.1, with reserve prices as in Remark 2.2);
--   3. every autobidding equilibrium leaves the item unsold, so its welfare is $0$;
--   4. the optimal welfare is $\sup_{x^*}\mathrm{Wel}(x^*)=1$.
--
--   The autobidder's bid is at most $M\cdot1=1$, below the reserve price $2$, so it can never win any part of the item. Definition 2.1 explicitly allows the item to stay unsold in this case. Hence no inequality $\mathrm{OPT}\le\rho\,\mathrm{Wel}(x)$ with a finite $\rho$ can hold for instances with reserve prices.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9), Definition 2.1 and Remark 2.2 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Proposition 2.6 needs the absence of reserve prices** (Proposition 2.6, p. 9, and Remark 2.2,
p. 8, arXiv:2602.09110v1). There is a valid instance with one autobidder, one item of value `1`, cap
`M = 1` and reserve price `2` that has an autobidding equilibrium, and every autobidding equilibrium
leaves the item unsold, so its welfare is `0`, while the optimal welfare `sup_{x*} Wel(x*)` is `1`.
With reserve prices, no bound of the form `OPT ≤ ρ · Wel(x)` holds. -/
theorem poa_needs_no_reserve :
    let I : Instance (Fin 1) (Fin 1) :=
      { val := fun _ _ => 1, M := 1, reserve := fun _ => 2, signal := fun _ _ => 0 }
    I.Valid ∧ (∃ m x, I.IsEquilibrium m x) ∧
      (∀ m x, I.IsEquilibrium m x → I.welfare x = 0) ∧ I.optAllocWelfare = 1 := by
  sorry

end AutobidInapprox
