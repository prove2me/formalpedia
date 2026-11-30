-- Prove2me | solution 1 for CyclicTypeChannel.condPairEntropy_val_15
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T22:22:55.203837+00:00
-- url     : https://prove2.me/submissions/4c6b3ffc-7270-48fa-a393-588bc2d08050

-- Sol generated from Shared/CyclicTypeChannelCRT.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Definitions.hex_38.hex_c0.Def_Shared_CyclicTypeChannelCRTLaw
import Theorems.hex_56.hex_51.Thm_CyclicTypeChannel_lb_15
import Theorems.hex_38.hex_c7.Thm_CyclicTypeChannel_lb_4
import Theorems.hex_7a.hex_c4.Thm_CyclicTypeChannel_lb_6
import Theorems.hex_4d.hex_9e.Thm_CyclicTypeChannel_lb_8
import Theorems.hex_8e.hex_0a.Thm_CyclicTypeChannel_uEnt_eq_countSum
import Theorems.hex_f6.hex_42.Thm_CyclicTypeChannel_lb_10
import Theorems.hex_66.hex_38.Thm_CyclicTypeChannel_lb_100
import Theorems.hex_64.hex_4b.Thm_CyclicTypeChannel_lb_12
import Theorems.hex_b3.hex_65.Thm_CyclicTypeChannel_lb_144
import Theorems.hex_8f.hex_7a.Thm_CyclicTypeChannel_lb_16
import Theorems.hex_72.hex_df.Thm_CyclicTypeChannel_lb_225
import Theorems.hex_00.hex_58.Thm_CyclicTypeChannel_lb_24
import Theorems.hex_47.hex_33.Thm_CyclicTypeChannel_lb_25
import Theorems.hex_f5.hex_64.Thm_CyclicTypeChannel_lb_256
import Theorems.hex_92.hex_47.Thm_CyclicTypeChannel_lb_32
import Theorems.hex_8d.hex_f3.Thm_CyclicTypeChannel_lb_36
import Theorems.hex_a3.hex_03.Thm_CyclicTypeChannel_lb_64
import Theorems.hex_8c.hex_1f.Thm_CyclicTypeChannel_lb_81
import Theorems.hex_7b.hex_55.Thm_CyclicTypeChannel_lb_9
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





/-! ### The abstract cyclic order `C15` -/





/-! ### CRT additivity of the type-pair information

For coprime cyclic orders the information carried by the unordered type pair of
a semiprime splits as a sum over the primary components. -/





/-! ### Evenness, not compositeness, is what breaks the cap -/








/-! ### A value beyond the reach of enumeration

`n = 60` has a sample CyclicTypeChannel.box of `3600` pairs, out of reach of direct kernel
enumeration; the CRT law computes it from the primary parts `4` and `15`. -/




open CyclicTypeChannel in
theorem solution: condPairEntropy 15 = (-262/225 : ℝ) + (13/25 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
  have himg : (CyclicTypeChannel.box 15).image (prodRes 15) = range 15 := by decide
  have e0 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 0} (typePair 15) = (-34/15 : ℝ) + (1 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 0}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 0} | typePair 15 q = v} : ℕ))
        = (↑[1, 2, 4, 8] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 0}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e1 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 1} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 1}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 1} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 1}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e2 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 2} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 2}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 2} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 2}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e3 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 3} (typePair 15) = (-16/15 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 3}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 3} | typePair 15 q = v} : ℕ))
        = (↑[2, 3, 4, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 3}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e4 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 4} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 4}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 4} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 4}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e5 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 5} (typePair 15) = (-34/15 : ℝ) + (1 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 5}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 5} | typePair 15 q = v} : ℕ))
        = (↑[1, 2, 4, 8] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 5}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e6 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 6} (typePair 15) = (-16/15 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 6}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 6} | typePair 15 q = v} : ℕ))
        = (↑[2, 3, 4, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 6}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e7 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 7} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 7}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 7} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 7}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e8 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 8} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 8}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 8} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 8}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e9 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 9} (typePair 15) = (-16/15 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 9}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 9} | typePair 15 q = v} : ℕ))
        = (↑[2, 3, 4, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 9}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e10 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 10} (typePair 15) = (-34/15 : ℝ) + (1 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 10}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 10} | typePair 15 q = v} : ℕ))
        = (↑[1, 2, 4, 8] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 10}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e11 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 11} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 11}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 11} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 11}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e12 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 12} (typePair 15) = (-16/15 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 12}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 12} | typePair 15 q = v} : ℕ))
        = (↑[2, 3, 4, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 12}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e13 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 13} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 13}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 13} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 13}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  have e14 : uEnt {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 14} (typePair 15) = (-4/5 : ℝ) + (2/5 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
    have h : (({x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 14}).image (typePair 15)).val.map
        (fun v => (#{q ∈ {x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 14} | typePair 15 q = v} : ℕ))
        = (↑[2, 2, 2, 3, 6] : Multiset ℕ) := by decide
    rw [uEnt_eq_countSum _ _ _ h,
      show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 14}) = 15 from by decide]
    norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256]
    ring
  rw [condPairEntropy, condEnt, himg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  norm_num [lb_4, lb_6, lb_8, lb_9, lb_10, lb_12, lb_15, lb_16, lb_24, lb_25, lb_32, lb_36, lb_64, lb_81, lb_100, lb_144, lb_225, lb_256, show (CyclicTypeChannel.box 15).card = 225 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 0}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 1}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 2}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 3}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 4}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 5}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 6}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 7}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 8}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 9}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 10}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 11}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 12}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 13}) = 15 from by decide,
    show (#{x ∈ CyclicTypeChannel.box 15 | prodRes 15 x = 14}) = 15 from by decide]
  ring
