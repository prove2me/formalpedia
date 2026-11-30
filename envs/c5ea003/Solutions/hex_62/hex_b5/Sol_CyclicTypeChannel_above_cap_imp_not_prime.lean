-- Prove2me | solution 1 for CyclicTypeChannel.above_cap_imp_not_prime
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T22:20:20.063984+00:00
-- url     : https://prove2.me/submissions/432a2bf1-a548-40e3-8fdf-7a5b944fc06f

-- Sol generated from Shared/CyclicTypeChannelPrime.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Definitions.hex_b3.hex_cc.Def_Shared_CyclicTypeChannelPrime
import Theorems.hex_ed.hex_75.Thm_CyclicTypeChannel_Ipair_prime_lt_one
import Theorems.hex_54.hex_17.Thm_CyclicTypeChannel_Ipair_val_2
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





/-! ## 2. The three fibres in the CyclicTypeChannel.box -/











/-! ## 3. The pair entropy -/



/-! ## 4. The conditional entropy -/











/-! ### The nonzero fibres -/









/-! ## 5. Consequences: the cap among prime orders -/







/-! ## 6. Cross-checks against the enumerated values

`Ipair 3` and `Ipair 5` were computed in `CyclicTypeChannelCRT.lean` by explicit
enumeration of the `9`- and `25`-element boxes.  Re-deriving them from the general
prime formula is an independent check of the closed form. -/




open CyclicTypeChannel in
theorem solution{n : ℕ} (h : 1 < Ipair n) : ¬ n.Prime := by
  intro hn
  rcases eq_or_ne n 2 with rfl | hne
  · rw [Ipair_val_2] at h
    exact lt_irrefl 1 h
  · exact absurd h (not_lt.2 (Ipair_prime_lt_one hn hne).le)
