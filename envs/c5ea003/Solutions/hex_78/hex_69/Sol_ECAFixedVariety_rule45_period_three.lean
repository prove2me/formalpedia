-- Prove2me | solution 1 for ECAFixedVariety.rule45_period_three
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T22:17:50.868177+00:00
-- url     : https://prove2.me/submissions/ee9dfcca-050d-44da-9cd7-d1fb81b5fe3e

-- Sol generated from Novelty/ECAFixedVarietyPeriodThree.lean
import Mathlib
import Definitions.hex_b7.hex_6e.Def_Novelty_ECAFixedVarietyCore
import Definitions.hex_3d.hex_e5.Def_Novelty_ECAFixedVarietyPeriodThree
import Theorems.hex_c1.hex_b1.Thm_ECAFixedVariety_mem_fixedSet_iff

/-!
# Period-three rigidity: the fixed-point variety depends on `n mod 3`

Wolfram's classification assigns a **single** class to a rule, independently of
the ring size `n`.  We show that the fixed-point variety cannot possibly encode
such an `n`-independent invariant, because for two of the most-studied rules —
the additive Rule 90 and the chaotic Rule 45 (both Wolfram class 3) — the
variety is governed by the arithmetic of `n mod 3`:

* `rule90_period_three`, `rule45_period_three` — every stationary configuration
  of Rule 90 or Rule 45 is invariant under the shift by `3`.
* `rule90_fixedSet_eq_zero_of_not_three_dvd` — if `3 ∤ n` then Rule 90 has only
  the zero configuration: dimension `0`.
* `rule90_exists_nonzero_fixed_of_three_dvd` — if `3 ∣ n` (and `n ≠ 0`) the
  variety is strictly bigger: it contains the `3`-periodic wave `011011…`.
* `rule90_hasFixedDim_le_two` — but it never exceeds dimension `2`; in
  particular `rule90_dim_lt_half`, so a class-3 rule violates the predicted
  `dim ≥ n/2` for all `n ≥ 5`.
* `rule45_fixedSet_empty_of_not_three_dvd` — the class-3 Rule 45 has an
  **empty** fixed-point variety when `3 ∤ n`, so no dimension is even definable.
* `rule45_exists_fixed_of_three_dvd` — while for `3 ∣ n` it is non-empty.

The common mechanism is the *transfer relation* of the fixed-point subshift: for
both rules two (resp. three) consecutive stationarity constraints force
`s_{i+3} = s_i`, and when `3` is invertible in `ZMod n` this collapses the whole
configuration to a constant, which the local rule then pins down.
-/

open ECAFixedVariety

/-! ### Consequences of shift-by-three invariance -/


/-! ### Rule 90 -/










/-! ### Rule 45 -/







open ECAFixedVariety in
theorem solution{n : ℕ} {s : Cfg n} (hs : s ∈ fixedSet 45 n) :
    ∀ i, s (i + 3) = s i := by
  rw [mem_fixedSet_iff] at hs
  have key : ∀ a b c d e : ZMod 2, localRuleZ 45 a b c = b → localRuleZ 45 b c d = c →
      localRuleZ 45 c d e = d → d = a := by decide
  intro i
  have h1 := hs (i + 1)
  have h2 := hs (i + 2)
  have h3 := hs (i + 3)
  rw [show i + 1 - 1 = i from by ring, show i + 1 + 1 = i + 2 from by ring] at h1
  rw [show i + 2 - 1 = i + 1 from by ring, show i + 2 + 1 = i + 3 from by ring] at h2
  rw [show i + 3 - 1 = i + 2 from by ring] at h3
  exact key _ _ _ _ _ h1 h2 h3
