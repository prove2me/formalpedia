-- Prove2me | Theorems.hex_d3.hex_db.Thm_HypersmoothCounterexamples_Comparisons_commonFutureBenchmarkBounds
-- name    : HypersmoothCounterexamples.Comparisons.commonFutureBenchmarkBounds
-- status  : Proved
-- author  : @username
-- created : 2026-11-27T15:04:22.203772+00:00
-- url     : https://prove2.me/theorems/d3db1aed-7224-4ed2-bef6-1313e4aa4af6
-- title:
--   Theorem 10.1 — Upper benchmark bounds for commuting Borel maps
-- statement:
--   Here $E_1$ is eventual equality of sequences of Cantor reals, and $E_3$ is the countable power of eventual equality of binary sequences. The symbols $E_1^{[G]}$ and $E_1^+$ denote the Bernoulli and Friedman–Stanley jumps, and $\ell_\infty$ is bounded difference on real sequences.
--
--   Let $E$ be the common-future relation of $d\ge2$ commuting Borel maps.
--   Then
--
--   $$
--    E<_B E_1^{[\mathbb Z^{d-1}]},\qquad E<_B E_1^+,\qquad
--    E<_B\ell_\infty,\qquad E_3\nleq_B E .
--   $$
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 10.1 (alph:jumps), TeX line 1436

import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.commonFutureBenchmarkBounds
    (d : ℕ) (hd : 2 ≤ d)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference ∧
      ¬ BorelReducible E3 (ActionRel (d := d) (X := X)) := by sorry
