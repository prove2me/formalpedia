-- Prove2me | solution 1 for CyclicTypeChannel.Ipair_val_10
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T22:03:47.6409+00:00
-- url     : https://prove2.me/submissions/66570da8-5965-4820-811b-437dcf2c8b06

-- Sol generated from Shared/CyclicTypeChannelValues.lean
import Mathlib
import Definitions.hex_e2.hex_c0.Def_Shared_CyclicTypeChannel
import Theorems.hex_9a.hex_b3.Thm_CyclicTypeChannel_Ipair_eq
import Theorems.hex_87.hex_de.Thm_CyclicTypeChannel_condPairEntropy_val_10
import Theorems.hex_66.hex_38.Thm_CyclicTypeChannel_lb_100
import Theorems.hex_f6.hex_42.Thm_CyclicTypeChannel_lb_10
import Theorems.hex_8f.hex_7a.Thm_CyclicTypeChannel_lb_16
import Theorems.hex_92.hex_47.Thm_CyclicTypeChannel_lb_32
import Theorems.hex_4d.hex_9e.Thm_CyclicTypeChannel_lb_8
import Theorems.hex_8e.hex_0a.Thm_CyclicTypeChannel_uEnt_eq_countSum
import Theorems.hex_64.hex_4b.Thm_CyclicTypeChannel_lb_12
import Theorems.hex_b3.hex_65.Thm_CyclicTypeChannel_lb_144
import Theorems.hex_f5.hex_64.Thm_CyclicTypeChannel_lb_256
import Theorems.hex_8d.hex_f3.Thm_CyclicTypeChannel_lb_36
import Theorems.hex_38.hex_c7.Thm_CyclicTypeChannel_lb_4
import Theorems.hex_7a.hex_c4.Thm_CyclicTypeChannel_lb_6
import Theorems.hex_a3.hex_03.Thm_CyclicTypeChannel_lb_64
/-
# Exact values of the cyclic splitting-type channel

Exact, closed-form evaluations of the type channel `H(T)`, the semiprime
type-pair entropy `H(Π)`, the conditional entropy `H(Π | N mod f)` and the
type-pair channel `I_pair = H(Π) - (1/φ(f)) ∑_c H(Π_c)` for the cyclic groups
`C₂, C₄, C₆, C₁₀, C₁₂, C₁₆`, i.e. for the cyclotomic fields
`Q(ζ₃), Q(ζ₅), Q(ζ₇), Q(ζ₁₁), Q(ζ₁₃), Q(ζ₁₇)`.

Every value is obtained from the count form `uEnt_eq_countSum` of the entropy
together with a kernel-checked enumeration of the fibre cardinalities over the
unit group.
-/

open CyclicTypeChannel

open Finset

set_option maxRecDepth 100000

/-! ### The `C2` channel: `Q(ζ_3)` -/





/-! ### The `C4` channel: `Q(ζ_5)` -/





/-! ### The `C6` channel: `Q(ζ_7)` -/





/-! ### The `C10` channel: `Q(ζ_11)` -/


/-- Exact entropy of the unordered type pair of a `C10` semiprime. -/
theorem pairEntropy_val_10 : pairEntropy 10 = (-93/50 : ℝ) + (2 : ℝ) * Real.logb 2 5 := by
  have h : ((CyclicTypeChannel.box 10).image (typePair 10)).val.map
      (fun v => (#{q ∈ CyclicTypeChannel.box 10 | typePair 10 q = v} : ℕ)) = (↑[1, 1, 2, 8, 8, 8, 8, 16, 16, 32] : Multiset ℕ) := by decide
  rw [pairEntropy, uEnt_eq_countSum _ _ _ h, show (CyclicTypeChannel.box 10).card = 100 from by decide]
  norm_num [lb_4, lb_6, lb_8, lb_10, lb_12, lb_16, lb_32, lb_36, lb_64, lb_100, lb_144, lb_256]
  ring



/-! ### The `C12` channel: `Q(ζ_13)` -/





/-! ### The `C16` channel: `Q(ζ_17)` -/






open CyclicTypeChannel in
theorem solution: Ipair 10 = (-47/25 : ℝ) + (12/25 : ℝ) * Real.logb 2 3 + (1 : ℝ) * Real.logb 2 5 := by
  rw [Ipair_eq, pairEntropy_val_10, condPairEntropy_val_10]
  ring
