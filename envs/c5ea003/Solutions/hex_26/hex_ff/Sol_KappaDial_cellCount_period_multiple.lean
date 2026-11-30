-- Prove2me | solution 1 for KappaDial.cellCount_period_multiple
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T23:47:57.488078+00:00
-- url     : https://prove2.me/submissions/285c560e-45e4-4ff8-8444-3ce6d240e695

-- Sol generated from Combinatorics/KappaRateDial.lean
import Mathlib
import Definitions.hex_2a.hex_4d.Def_Combinatorics_KappaRateDial
import Theorems.hex_11.hex_ba.Thm_KappaDial_card_period_eq_kappaRaw
import Theorems.hex_66.hex_99.Thm_KappaDial_cellCount_block
import Theorems.hex_c9.hex_4d.Thm_KappaDial_dvd_modulus
/-
# The κ rate–dial: divisibility patterns are a rate dial, not a position dial

This file formalises, for an arbitrary finite set `P` of primes, the *divisibility cell
decomposition* of the integers and proves the two complementary statements that were
isolated empirically in the `κ`-composition layer:

* **Rate dial.** The number of integers in one full period `L = ∏_{p ∈ P} p` lying in the
  cell prescribed by a sign pattern `σ : ℕ → Bool` (`p ∣ v` exactly when `σ p = true`) is
  *exactly* the multiplicative quantity
  `κ(σ) = ∏_{p ∈ P} (if σ p then 1 else p - 1)`  (`card_period_eq_kappaRaw`).
  So the divisibility pattern rescales the *rate* by a completely factorised amount.

* **Not a position dial.** The very same count is *exactly* reproduced in every translated
  period block (`cellCount_block`), so counting over `m` periods is exactly `m · κ(σ)`
  (`cellCount_period_multiple`): the drift in the block index `t` is identically zero, and
  the ratio of two cell rates is independent of the number of periods observed
  (`cellCount_ratio_scale_invariant`) — the law is scale-carrying.

Structural consequences proved here:

* the extremal (all-cleared) cell is exactly the set of totatives, and its rate is
  `Nat.totient L` (`kappaRaw_all_false_eq_totient`, `inCell_all_false_iff_coprime`);
* `κ(σ) ≤ Nat.totient L` for every pattern, with the *sharp* equality criterion
  (`kappaRaw_eq_totient_iff`);
* `1 ≤ κ(σ)` with the dual sharp criterion (`kappaRaw_eq_one_iff`), so the full spread of
  the dial is exactly the factor `Nat.totient L` (`kappa_spread`);
* the prime `2` is a **dead coordinate** of the dial: flipping `σ` at `2` never changes the
  rate (`kappaRaw_flip_two`) — the modulation is carried by the odd primes only;
* the cells tile a period: `∑_{T ⊆ P} κ(σ_T) = L` (`sum_kappaRaw_powerset`).

## Lab notes (experimental data feeding these statements)

For `P = {2,3,5,7}`, `L = 210`:

| pattern (dividing primes) | κ | κ/(L/2^4) |
| --- | --- | --- |
| ∅ (all cleared)      | 48 | 3.657 |
| {2}                  | 48 | 3.657 |
| {7}                  |  8 | 0.610 |
| {2,3,5}              |  6 | 0.457 |
| {2,3,5,7}            |  1 | 0.076 |

The empirical observation that the *top* and *bottom* cells reproduce across independent
samples, while the positional profile stays flat to within measurement noise, is here
upgraded to an exact theorem: the positional profile is *identically* flat, and the top /
bottom cells are `∅` and `P` up to the dead `2`-coordinate.
-/


open Finset

open KappaDial

/-! ## Definitions -/






/-! ## Elementary properties of the modulus -/



/-! ## Periodicity: the cell predicate only sees `v` modulo the period -/



/-! ## The Chinese-remainder counting lemma -/



/-! ## The rate law: exact cell counts over one period -/


lemma cellCount_zero_modulus (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (σ : ℕ → Bool) :
    cellCount P σ 0 (modulus P) = kappaRaw P σ := by
  rw [← card_period_eq_kappaRaw P hP σ, cellCount, Finset.range_eq_Ico]

/-! ## The positional law: exact flatness in the block index -/

lemma cellCount_split (P : Finset ℕ) (σ : ℕ → Bool) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    cellCount P σ a c = cellCount P σ a b + cellCount P σ b c := by
  unfold cellCount
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)




/-! ## Structure of the dial: extremes, totatives, and the dead 2-coordinate -/



  







/-! ## Closure: the cells tile a period -/



/-! ## The dichotomy theorem -/


/-! ## Worked instance: `P = {2,3,5,7}`, `L = 210` -/












open KappaDial in
theorem solution(P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (σ : ℕ → Bool)
    (m : ℕ) : cellCount P σ 0 (m * modulus P) = m * kappaRaw P σ := by
  induction m with
  | zero => simp [cellCount]
  | succ n ih =>
      have hle1 : 0 ≤ n * modulus P := Nat.zero_le _
      have hle2 : n * modulus P ≤ (n + 1) * modulus P := by
        exact Nat.mul_le_mul_right _ (by omega)
      rw [cellCount_split P σ 0 (n * modulus P) ((n + 1) * modulus P) hle1 hle2, ih]
      have e : (n + 1) * modulus P = n * modulus P + modulus P := by ring
      rw [e, cellCount_block P σ (fun p hp => dvd_modulus P hp) n,
        cellCount_zero_modulus P hP σ]
      ring
