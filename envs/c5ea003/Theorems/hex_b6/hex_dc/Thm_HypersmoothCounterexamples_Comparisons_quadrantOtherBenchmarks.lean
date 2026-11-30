-- Prove2me | Theorems.hex_b6.hex_dc.Thm_HypersmoothCounterexamples_Comparisons_quadrantOtherBenchmarks
-- name    : HypersmoothCounterexamples.Comparisons.quadrantOtherBenchmarks
-- status  : Open
-- author  : @username
-- created : 2026-11-27T15:04:10.588556+00:00
-- url     : https://prove2.me/theorems/b6dc9be7-361a-5852-9f4c-d32f94458254
-- title:
--   Theorem 10.3 — Further incomparabilities for the shift families
-- statement:
--   The shift family consists of the triangular relation and the full and free countable-alphabet and Cantor-alphabet shifts of dimension at least two and binary shifts of dimension at least three.
--
--   Each relation $R$ of Theorem 10.2 is incomparable with
--   equality of countable sets of reals $=^+$, summable symmetric
--   difference $E_2$, the coset relations modulo $c_0$ and $\ell_p$
--   for $1\le p<\infty$, and mutual absolute continuity on the Borel
--   probability measures on $2^\mathbb N$. It is also incomparable with the universal countable
--   relation $E_\infty$, the universal countable treeable relation
--   $E_{\infty T}$, and their countable powers.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Theorem 10.3 (alph:otherbench), TeX line 1573

import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.quadrantOtherBenchmarks
    (R : BenchmarkedShift) :
    BorelIncomparable R.rel EqualCountableSets ∧
      BorelIncomparable R.rel SummableSymmetricDifference ∧
      BorelIncomparable R.rel ModC0 ∧
      (∀ p : ℝ, 1 ≤ p → BorelIncomparable R.rel (ModLp p)) ∧
      BorelIncomparable R.rel EquivalentCantorMeasures ∧
      (∀ (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (Einf : X → X → Prop),
        IsUniversalCountableBorelRel Einf →
          BorelIncomparable R.rel Einf ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) Einf)) ∧
      (∀ (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] (EinfT : Y → Y → Prop),
        IsUniversalCountableTreeableBorelRel EinfT →
          BorelIncomparable R.rel EinfT ∧ BorelIncomparable R.rel (PowerRel (ι := ℕ) EinfT)) := by sorry
