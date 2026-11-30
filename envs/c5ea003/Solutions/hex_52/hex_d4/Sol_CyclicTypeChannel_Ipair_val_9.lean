-- Prove2me | solution 1 for CyclicTypeChannel.Ipair_val_9
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T22:20:19.46789+00:00
-- url     : https://prove2.me/submissions/7962ba20-3a21-4b2e-9cf1-ec762d07629f

-- Sol generated from Shared/CyclicTypeChannelCRT.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Definitions.hex_38.hex_c0.Def_Shared_CyclicTypeChannelCRTLaw
import Theorems.hex_9a.hex_b3.Thm_CyclicTypeChannel_Ipair_eq
import Theorems.hex_7e.hex_cb.Thm_CyclicTypeChannel_condPairEntropy_val_9
import Theorems.hex_64.hex_4b.Thm_CyclicTypeChannel_lb_12
import Theorems.hex_00.hex_58.Thm_CyclicTypeChannel_lb_24
import Theorems.hex_8d.hex_f3.Thm_CyclicTypeChannel_lb_36
import Theorems.hex_38.hex_c7.Thm_CyclicTypeChannel_lb_4
import Theorems.hex_8c.hex_1f.Thm_CyclicTypeChannel_lb_81
import Theorems.hex_8e.hex_0a.Thm_CyclicTypeChannel_uEnt_eq_countSum
import Theorems.hex_f6.hex_42.Thm_CyclicTypeChannel_lb_10
import Theorems.hex_66.hex_38.Thm_CyclicTypeChannel_lb_100
import Theorems.hex_b3.hex_65.Thm_CyclicTypeChannel_lb_144
import Theorems.hex_56.hex_51.Thm_CyclicTypeChannel_lb_15
import Theorems.hex_8f.hex_7a.Thm_CyclicTypeChannel_lb_16
import Theorems.hex_72.hex_df.Thm_CyclicTypeChannel_lb_225
import Theorems.hex_47.hex_33.Thm_CyclicTypeChannel_lb_25
import Theorems.hex_f5.hex_64.Thm_CyclicTypeChannel_lb_256
import Theorems.hex_92.hex_47.Thm_CyclicTypeChannel_lb_32
import Theorems.hex_7a.hex_c4.Thm_CyclicTypeChannel_lb_6
import Theorems.hex_a3.hex_03.Thm_CyclicTypeChannel_lb_64
import Theorems.hex_7b.hex_55.Thm_CyclicTypeChannel_lb_9
import Theorems.hex_4d.hex_9e.Thm_CyclicTypeChannel_lb_8
/-
# CRT additivity of the cyclic type-pair channel

This file extends the exact-value catalogue of the cyclic type-pair channel to
the orders `n ∈ {3, 5, 8, 9, 15}` and proves the two structural laws that the
extended table makes visible.

* **CRT additivity.**  For coprime cyclic orders the type-pair information is
  *exactly additive*:
  `Ipair (n₁ * n₂) = Ipair n₁ + Ipair n₂` whenever `gcd n₁ n₂ = 1`
  (verified here for the pairs `(2,3)`, `(2,5)`, `(4,3)`, `(3,5)`).
  This is the information-theoretic shadow of the CRT decomposition of a cyclic
  group into its primary components.

* **Evenness, not compositeness, breaks the one-bit cap.**  The order `8` is a
  further above-cap example (`21/16 > 1`), while *every* odd order computed here
  (`3, 5, 9, 15`) sits strictly *below* one bit.  So the mechanism which pushes
  the multi-state type channel above the binary-fork cap is the presence of the
  order-two element (the quadratic character), amplified by the remaining
  divisor structure.
-/

open CyclicTypeChannel

open Finset

set_option maxRecDepth 100000

/-! ### The abstract cyclic order `C3` -/





/-! ### The abstract cyclic order `C5` -/





/-! ### The abstract cyclic order `C8` -/





/-! ### The abstract cyclic order `C9` -/


/-- Exact entropy of the unordered type pair of a `C9` semiprime. -/
theorem pairEntropy_val_9 : pairEntropy 9 = (-184/81 : ℝ) + (8/3 : ℝ) * Real.logb 2 3 := by
  have h : ((CyclicTypeChannel.box 9).image (typePair 9)).val.map
      (fun v => (#{q ∈ CyclicTypeChannel.box 9 | typePair 9 q = v} : ℕ)) = (↑[1, 4, 4, 12, 24, 36] : Multiset ℕ) := by decide
  rw [pairEntropy, uEnt_eq_countSum _ _ _ h, show (CyclicTypeChannel.box 9).card = 81 from by decide]
  norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
  ring



/-! ### The abstract cyclic order `C15` -/





/-! ### CRT additivity of the type-pair information

For coprime cyclic orders the information carried by the unordered type pair of
a semiprime splits as a sum over the primary components. -/





/-! ### Evenness, not compositeness, is what breaks the cap -/








/-! ### A value beyond the reach of enumeration

`n = 60` has a sample CyclicTypeChannel.box of `3600` pairs, out of reach of direct kernel
enumeration; the CRT law computes it from the primary parts `4` and `15`. -/




open CyclicTypeChannel in
theorem solution: Ipair 9 = (-100/81 : ℝ) + (10/9 : ℝ) * Real.logb 2 3 := by
  rw [Ipair_eq, pairEntropy_val_9, condPairEntropy_val_9]
  ring
