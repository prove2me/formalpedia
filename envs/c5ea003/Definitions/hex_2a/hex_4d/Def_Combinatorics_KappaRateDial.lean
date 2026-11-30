-- Prove2me | Definitions.hex_2a.hex_4d.Def_Combinatorics_KappaRateDial
-- name    : Combinatorics_KappaRateDial
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-11T20:43:58.372882+00:00
-- url     : https://prove2.me/theorems/2a4da35e-2167-455f-9282-49d3fa4c1eee
-- title:
--   Aether Catalog definitions — Combinatorics_KappaRateDial
-- statement:
--   Definition bundle for the Aether Catalog module `Combinatorics.KappaRateDial`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Combinatorics/KappaRateDial.lean by skeleton subtraction
import Mathlib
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

namespace KappaDial

/-! ## Definitions -/

/-- `InCell P σ v` says that `v` realises the divisibility pattern `σ` on the prime set `P`:
for each `p ∈ P` we have `p ∣ v` exactly when `σ p = true`. -/
def InCell (P : Finset ℕ) (σ : ℕ → Bool) (v : ℕ) : Prop := ∀ p ∈ P, (p ∣ v ↔ σ p = true)

instance (P : Finset ℕ) (σ : ℕ → Bool) : DecidablePred (InCell P σ) := by
  intro v; unfold InCell; infer_instance

/-- The period of the cell decomposition: the (squarefree) product of the primes in `P`. -/
def modulus (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

/-- The raw rate `κ(σ)` of the cell `σ`: the predicted number of representatives per period. -/
def kappaRaw (P : Finset ℕ) (σ : ℕ → Bool) : ℕ := ∏ p ∈ P, (if σ p then 1 else p - 1)

/-- The number of members of the cell `σ` in the window `[a, b)`. -/
def cellCount (P : Finset ℕ) (σ : ℕ → Bool) (a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (InCell P σ)).card

/-! ## Elementary properties of the modulus -/



/-! ## Periodicity: the cell predicate only sees `v` modulo the period -/



/-! ## The Chinese-remainder counting lemma -/



/-! ## The rate law: exact cell counts over one period -/



/-! ## The positional law: exact flatness in the block index -/





/-! ## Structure of the dial: extremes, totatives, and the dead 2-coordinate -/



  







/-! ## Closure: the cells tile a period -/



/-! ## The dichotomy theorem -/


/-! ## Worked instance: `P = {2,3,5,7}`, `L = 210` -/

section Example

/-- The prime set of the worked example. -/
def P4 : Finset ℕ := {2, 3, 5, 7}








end Example

end KappaDial


