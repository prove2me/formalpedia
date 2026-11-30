-- Prove2me | solution 1 for ECAFixedVariety.rule90_fixedSet_eq_zero_of_not_three_dvd
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T22:23:38.917551+00:00
-- url     : https://prove2.me/submissions/4904a284-c96f-473f-8126-1d304f7b6b61

-- Sol generated from Novelty/ECAFixedVarietyPeriodThree.lean
import Mathlib
import Definitions.hex_b7.hex_6e.Def_Novelty_ECAFixedVarietyCore
import Definitions.hex_3d.hex_e5.Def_Novelty_ECAFixedVarietyPeriodThree
import Theorems.hex_c1.hex_b1.Thm_ECAFixedVariety_mem_fixedSet_iff
import Theorems.hex_2e.hex_3f.Thm_ECAFixedVariety_shift_one_of_period_coprime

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

/-- If `3` is invertible modulo `n`, shift-by-three invariance upgrades to
shift-by-one invariance: the configuration is constant. -/
lemma shift_one_of_period_three {n : ℕ} (hn : ¬ (3 ∣ n)) {s : Cfg n}
    (h : ∀ i, s (i + 3) = s i) : ∀ i, s (i + 1) = s i := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, rfl⟩
  have hcop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hn
  refine shift_one_of_period_coprime hn0 hcop ?_
  intro i
  have hi := h i
  simpa using hi

/-! ### Rule 90 -/

/-- Rule 90 is the additive rule `l + r`. -/
lemma rule90_local_iff : ∀ l c r : ZMod 2, localRuleZ 90 l c r = c ↔ l + r = c := by decide


/-- **Transfer relation for Rule 90.**  Two consecutive stationarity constraints
force the shift-by-three symmetry. -/
lemma rule90_period_three {n : ℕ} {s : Cfg n} (hs : s ∈ fixedSet 90 n) :
    ∀ i, s (i + 3) = s i := by
  rw [mem_fixedSet_iff] at hs
  have key : ∀ a b c d : ZMod 2,
      localRuleZ 90 a b c = b → localRuleZ 90 b c d = c → d = a := by decide
  intro i
  have h1 := hs (i + 1)
  have h2 := hs (i + 2)
  rw [show i + 1 - 1 = i from by ring, show i + 1 + 1 = i + 2 from by ring] at h1
  rw [show i + 2 - 1 = i + 1 from by ring, show i + 2 + 1 = i + 3 from by ring] at h2
  exact key _ _ _ _ h1 h2







/-! ### Rule 45 -/







open ECAFixedVariety in
theorem solution{n : ℕ} (hn : ¬ (3 ∣ n)) :
    fixedSet 90 n = {0} := by
  ext s
  rw [Set.mem_singleton_iff]
  constructor
  · intro hs
    have hshift := shift_one_of_period_three hn (rule90_period_three hs)
    rw [mem_fixedSet_iff] at hs
    funext i
    show s i = 0
    have hprev : s i = s (i - 1) := by
      have := hshift (i - 1)
      rwa [show i - 1 + 1 = i from by ring] at this
    have hnext : s (i + 1) = s i := hshift i
    have h := hs i
    rw [rule90_local_iff, hnext, ← hprev] at h
    -- `s i + s i = s i` forces `s i = 0`
    have : ∀ x : ZMod 2, x + x = x → x = 0 := by decide
    exact this _ h
  · rintro rfl
    rw [mem_fixedSet_iff]
    intro i
    simp [show localRuleZ 90 0 0 0 = 0 from by decide]
