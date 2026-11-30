-- Prove2me | solution 1 for ErdosProblems.Erdos269.exists_len_quadratic_div_lt
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-27T21:54:46.188768+00:00
-- url     : https://prove2.me/submissions/12bcf4ab-4743-4345-a88d-0e510f94694e

import Definitions.hex_0f.hex_6b.Def_ErdosProblems_Erdos269_BoundedRadixTailEscape
import Definitions.hex_c6.hex_78.Def_ErdosProblems_Erdos269_ResidueEscape
import Definitions.hex_a7.hex_8a.Def_ErdosProblems_Erdos269_ThreePrimeRunningLcm
import Definitions.hex_d9.hex_16.Def_ErdosProblems_Erdos269_RestrictedFloorSum
import Definitions.hex_df.hex_f9.Def_ErdosProblems_Erdos269_DyadicBlockMassIdentity
import Definitions.hex_9f.hex_10.Def_ErdosProblems_Erdos269_DyadicBlockThresholdPartition
import Definitions.hex_c3.hex_f4.Def_ErdosProblems_Erdos269_DyadicOrderedTailRecurrence
import Definitions.hex_a8.hex_a1.Def_ErdosProblems_Erdos269_DyadicShellSummability
import Definitions.hex_62.hex_7a.Def_ErdosProblems_Erdos269_IntegralBranchExtinction
import Definitions.hex_88.hex_ba.Def_ErdosProblems_Erdos269_RationalLatticeReduction
import Definitions.hex_3e.hex_ad.Def_ErdosProblems_Erdos269_RationalityCarryBridge
import Theorems.hex_7d.hex_3a.Thm_ErdosProblems_Erdos269_exists_pow_gt_quadratic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős #269: the cofinal local-window escape producer is *equivalent* to the target

`RationalityCarryBridge` closes the rationality-to-carry bridge and derives

  `ActualCofinalLocalWindowEscape → Irrational (Σ_{h ∈ ⟨2,3,5⟩} 1/H(h))`.

The producer was therefore recorded as a *strictly stronger, target-deciding*
open route.  This module proves the **converse**, unconditionally:

  `Irrational (Σ_{h ∈ ⟨2,3,5⟩} 1/H(h)) → ActualCofinalLocalWindowEscape`,

so the two are exactly equivalent (`actualCofinalLocalWindowEscape_iff`,
`actualCofinalLocalWindowEscape_iff_irrational_value`).

## What this proves and what it does not

It **proves** an exact equivalence of two propositions.  It does **not** prove
either of them.  **Erdős #269 remains open.**  The mathematical content is a
*no-go for the producer as a reduction*: `ActualCofinalLocalWindowEscape` is
not a weaker, more tractable statement one could hope to attack by
window/anti-concentration arguments and thereby obtain irrationality; proving
it is literally proving Erdős #269.  Any future effort spent on the producer
must be justified as an attack on the target itself.

## The mechanism

Let `X_a = trueNormalizedState a` be the genuine half-height normalized tail,
`b` the actual radix word and `m` the actual ordered digit, so
`X_{a+1} = b_a X_a - m_a`, `0 < X_a ≤ 90 (a+1)^2`.  Unrolling across a window
`[lo, lo+len)` gives, over the reals,

  `X_{lo+len} = W X_lo - F`,   `W = windowBase b lo len`,  `F = windowForcing b m lo len`.

If the least positive residue `r` of `-(B F)` modulo `W` satisfies `r ≤ K` with
`K = B · 90 (lo+len+1)^2`, then writing `r + B F = W k'` and substituting
`F = W X_lo - X_{lo+len}` yields the *exact* identity

  `W · (B X_lo - k) = B X_{lo+len} - r`,  `k = -k'`,

and since `0 < B X_{lo+len} ≤ K` and `0 < r ≤ K`, we get
`dist(B X_lo, ℤ) ≤ K / W ≤ K / 2^len` (`near_integer_of_residue_le`).

That is the whole story: the residue can only stay short if `B X_lo` is
exponentially well approximated by an integer at *every* window length.  As
`K` grows quadratically in `len` and `W ≥ 2^len` grows exponentially, an
irrational `B X_lo` forces the residue to escape at some finite `len`
(`cofinalLocalWindowEscape_of_irrational`), and conversely a short residue at
every window is exactly the rational/integral-carry branch the bridge already
consumes.

The exponential-beats-quadratic step is kept elementary and
`Nat`-only (`exists_pow_gt_quadratic`, via `n < 2^n` at window length `3n`),
so nothing here depends on limit machinery.
-/

namespace ErdosProblems.Erdos269
open scoped BigOperators

/-! ## The real window identity for the genuine normalized state -/







/-! ## Irrationality transfers from the value to every normalized state -/





/-! ## Exponential beats quadratic, elementarily -/



/-! ## The core inequality: a short residue pins `B X_lo` near an integer -/



/-! ## The converse of the bridge -/
end ErdosProblems.Erdos269

open scoped BigOperators
open ErdosProblems in
open ErdosProblems.Erdos269 in
theorem solution (c lo : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ len : ℕ, 0 < len ∧ ((c * (lo + len + 1) ^ 2 : ℕ) : ℝ) / 2 ^ len < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨len, hlenpos, hlen⟩ := exists_pow_gt_quadratic (N * c) lo
  refine ⟨len, hlenpos, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have h5 : (1 : ℝ) < (N : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hN
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ len := by positivity
  have hKlt : ((c * (lo + len + 1) ^ 2 : ℕ) : ℝ) * (N : ℝ) < (2 : ℝ) ^ len := by
    have hnat : N * (c * (lo + len + 1) ^ 2) < 2 ^ len := by
      have heq : N * (c * (lo + len + 1) ^ 2) = N * c * (lo + len + 1) ^ 2 := by ring
      rw [heq]
      exact hlen
    have hcast := (Nat.cast_lt (α := ℝ)).2 hnat
    push_cast at hcast ⊢
    nlinarith [hcast]
  rw [div_lt_iff₀ h2pos]
  by_contra hbc
  rw [not_lt] at hbc
  have h1 : ε * 2 ^ len * (N : ℝ) ≤ ((c * (lo + len + 1) ^ 2 : ℕ) : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hbc hNpos.le
  have h2 : ε * 2 ^ len * (N : ℝ) < 2 ^ len := lt_of_le_of_lt h1 hKlt
  have h3 : (ε * (N : ℝ)) * 2 ^ len < 1 * 2 ^ len := by nlinarith [h2]
  have h4 : ε * (N : ℝ) < 1 := lt_of_mul_lt_mul_right h3 h2pos.le
  nlinarith [h4, h5]
