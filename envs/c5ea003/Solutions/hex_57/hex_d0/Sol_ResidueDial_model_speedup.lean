-- Prove2me | solution 1 for ResidueDial.model_speedup
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T06:50:38.455324+00:00
-- url     : https://prove2.me/submissions/74ccfefb-99aa-4298-95be-9accb89e12e7

-- Sol generated from Cryptography/ResidueDial/Core.lean
import Mathlib
import Definitions.hex_19.hex_be.Def_Cryptography_ResidueDial_Core
import Theorems.hex_4d.hex_88.Thm_ResidueDial_dialCost_ne_zero
import Theorems.hex_23.hex_b4.Thm_ResidueDial_sum_scanCost

/-!
# The residue-dial speedup law and the universal cap `4/3`

A *residue dial* is the simplest conceivable oracle that a factoring scan can be
handed: a modulus `M`, a set `K` of residue classes modulo `M`, and the promise
that the sought factor's class lies in `K` or does not.  Empirically (paper 88)
the best speedup such a filter can buy a scanning algorithm follows a fixed
curve in the *density* `θ = |K| / φ(M)` alone.  This file turns that empirical
curve into a theorem for the whole congruence stratum.

## The model

The scan has `n = φ(M)` admissible residue classes; the target class `t` is
uniform among them.  The dial-aware algorithm scans the `k = |K|` kept classes
first and, if the target is not there, is forced back onto the full scan.  Its
cost on target `t` is therefore

  `cost t = if t ∈ K then k else n`,

whose average over `t` is `expectedScanCost`.  Normalising by the baseline `n`
gives the *exact law*

  `expectedScanCost / n = 1 - θ + θ²`,  `Speedup = 1 / (1 - θ + θ²)`.

## Scope (read this before quoting the constant)

The model is a *single-pass scan*: the dial reorders the candidate classes, but a
class once scheduled is paid for.  If the dial's answer instead lets the
algorithm **skip** the rejected classes outright, the cost is `Σ θᵢ²` and no
universal cap holds — a balanced `r`-symbol full reveal then buys exactly `r`
(`ResidueDial.revealSpeedup_uniform` in `MultiSymbol.lean`).  So `4/3` is a
theorem about scan-order algorithms, not about arbitrary use of congruence
information; `Accounting.lean` and `MultiSymbol.lean` chart the boundary.

## Main results

* `expectedScanCost_eq` — Claim A: the exact law, derived from the finite model
  by summation, for an arbitrary filter `K` in an arbitrary finite class space.
* `dialCost_ge_three_quarters`, `speedup_le_four_thirds` — the **universal cap**
  `Speedup ≤ 4/3`, with equality exactly at `θ = 1/2`
  (`speedup_eq_four_thirds_iff`).
* `speedup_lt_two` — the barrier-4 converse in the asked form: a residue dial
  can never buy a factor-`2` speedup.
* `speedup_of_trivial` — trivial filters (`θ = 0`, `θ = 1`) buy exactly `1`.
* `speedup_strictMonoOn`, `speedup_strictAntiOn`, `isGreatest_speedup` — the
  shape of the curve and that `4/3` really is the maximum over `θ ∈ [0,1]`.
* `dialSpeedup_le_four_thirds` and `exists_dial_speedup_eq_four_thirds` — the
  cap and its attainment for genuine residue dials `K ⊆ (ZMod M)ˣ`; the
  attaining sets are *arbitrary* half-density sets, no character structure is
  required (Lemma B2, see `Converse.lean`).

Everything below depends on `K` only through its cardinality; that is the
content of the structure-blindness corollaries collected in `Converse.lean`.
-/

open ResidueDial

open Finset

/-! ## The law -/




















/-! ## Claim A: deriving the law from the finite scan model -/

variable {α : Type*} [Fintype α] [DecidableEq α]




/-- **Claim A (exact law).**  For *any* filter `K` in *any* finite class space,
the expected scan cost is the baseline `n` times `1 - θ + θ²`, where
`θ = |K| / n`.  No structure of `K` enters. -/
theorem expectedScanCost_eq (K : Finset α) (hn : 0 < Fintype.card α) :
    expectedScanCost K =
      (Fintype.card α : ℝ) * dialCost ((K.card : ℝ) / (Fintype.card α : ℝ)) := by
  have hn' : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [expectedScanCost, sum_scanCost, dialCost]
  field_simp
  ring



/-! ## Genuine residue dials -/








open ResidueDial in
theorem solution(K : Finset α) (hn : 0 < Fintype.card α) :
    (Fintype.card α : ℝ) / expectedScanCost K
      = speedup ((K.card : ℝ) / (Fintype.card α : ℝ)) := by
  have hn' : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc := dialCost_ne_zero ((K.card : ℝ) / (Fintype.card α : ℝ))
  rw [expectedScanCost_eq K hn, speedup]
  field_simp
