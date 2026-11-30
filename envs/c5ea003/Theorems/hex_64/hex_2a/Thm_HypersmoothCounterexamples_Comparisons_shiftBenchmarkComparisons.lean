-- Prove2me | Theorems.hex_64.hex_2a.Thm_HypersmoothCounterexamples_Comparisons_shiftBenchmarkComparisons
-- name    : HypersmoothCounterexamples.Comparisons.shiftBenchmarkComparisons
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:16.813409+00:00
-- url     : https://prove2.me/theorems/642a6e5d-dd11-4fee-b880-0609ba58814d
-- title:
--   Theorem 1.5 — Main benchmark comparisons for quadrant shifts
-- statement:
--   Write $B_d$, $I_d$, and $C_d$ for the full binary, countable-alphabet, and Cantor-alphabet shifts. Here $E_0$ is eventual equality of binary sequences, $E_1$ is eventual equality of sequences of Cantor reals, and $E_3$ is the countable product of $E_0$.
--
--   Let $R$ be the relation of Theorem 1.1, one of $I_d,C_d$
--   for $d\ge2$, or $B_d$ for $d\ge3$. Then $E_1<_B R$, and $R$ is
--   Borel incomparable with both $E_3=E_0^\mathbb N$ and $E_1^\mathbb N$.
--   These comparisons also hold on the free parts of those full shifts.
--   Every common-future relation of $d\ge2$ commuting Borel maps is
--   strictly below the Bernoulli jump $E_1^{[\mathbb Z^{d-1}]}$, the
--   Friedman--Stanley jump $E_1^+$, and bounded difference on
--   $\mathbb R^\mathbb N$. For the binary shift in dimension three the sharper
--   bound $B_3<_B E_1^{[\mathbb Z]}$ holds.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 1.5 (main:bench), TeX line 104

import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.shiftBenchmarkComparisons :
    (∀ R : BenchmarkedShift,
      BorelStrict E1 R.rel ∧ BorelIncomparable R.rel E3 ∧
        BorelIncomparable R.rel (PowerRel (ι := ℕ) E1)) ∧
    (∀ (d : ℕ) (_ : 2 ≤ d) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
        [AddAction (Quadrant d) X],
      (∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) →
      BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference) ∧
    BorelStrict (ShiftRel 3 Bool) (BernoulliJump (G := ℤ) E1) := by sorry
