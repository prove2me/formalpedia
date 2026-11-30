-- Prove2me | Theorems.hex_32.hex_cd.Thm_CyclicTypeChannel_card_nonzero_fiber_pp
-- name    : CyclicTypeChannel.card_nonzero_fiber_pp
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T19:21:43.629684+00:00
-- url     : https://prove2.me/theorems/32cd73c8-18b0-4d16-8ceb-21bee1066d48
-- title:
--   Card nonzero fiber pp
-- statement:
--   Formal statement of `CyclicTypeChannel.card_nonzero_fiber_pp` from the Aether Catalog (Shared). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem CyclicTypeChannel.card_nonzero_fiber_pp{p c : ℕ} (hp : p.Prime) (hc : c < p) (hc0 : c ≠ 0) :
--       #{x ∈ {y ∈ box p | prodRes p y = c} | typePair p x = (p, p)} = p - 2 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/CyclicTypeChannelPrime.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/CyclicTypeChannelPrime.lean#L437

-- Thm stub generated from Shared/CyclicTypeChannelPrime.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Definitions.hex_b3.hex_cc.Def_Shared_CyclicTypeChannelPrime
/-
# The prime cyclic order: a closed form for the type-pair channel

The exact-value files compute the type-pair channel `Ipair n` for a finite list of
cyclic orders.  This file closes the *prime* case in complete generality: for
every prime `p` the channel of the cyclic order `C p` is

  `Ipair p = log₂ p - (p-1)(2p-1)/p² · log₂ (p-1) + (p-1)(p-2)/p² · log₂ (p-2)`.

(`Ipair_prime`; the two exact values `Ipair 3` and `Ipair 5` recorded in
`CyclicTypeChannelCRT.lean` are the instances `p = 3, 5`.)

Two consequences:

* `Ipair_prime_lt_one`: every **odd** prime order is *strictly below* the one-bit
  binary-fork cap, so among prime cyclic orders the cap is attained exactly at
  `p = 2` (`Ipair_prime_eq_one_iff`).  This upgrades the isolated computations
  `Ipair 3 < 1`, `Ipair 5 < 1` to an infinite statement and shows that the
  above-cap phenomenon of `C₄, C₆, C₁₀, C₁₂, C₁₆` is genuinely a *composite*
  phenomenon: a prime cyclic order has only two splitting types, and its fork is
  exactly the binary fork that papers 72–74 capped.
* `above_cap_imp_not_prime`: breaking the cap forces the cyclic order to be
  composite.
-/

open CyclicTypeChannel

open Finset

/-! ## 1. The splitting type of a prime cyclic order -/





/-! ## 2. The three fibres in the box -/











/-! ## 3. The pair entropy -/



/-! ## 4. The conditional entropy -/











/-! ### The nonzero fibres -/

theorem CyclicTypeChannel.card_nonzero_fiber_pp{p c : ℕ} (hp : p.Prime) (hc : c < p) (hc0 : c ≠ 0) :
    #{x ∈ {y ∈ box p | prodRes p y = c} | typePair p x = (p, p)} = p - 2 := by sorry
