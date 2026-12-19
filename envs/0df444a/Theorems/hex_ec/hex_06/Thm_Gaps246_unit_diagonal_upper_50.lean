-- Prove2me | Theorems.hex_ec.hex_06.Thm_Gaps246_unit_diagonal_upper_50
-- name    : Gaps246.unit_diagonal_upper_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:01:48.048537+00:00
-- url     : https://prove2.me/theorems/ec06d893-20d0-5340-9ed4-d49c4ce1a5a7
-- title:
--   Reciprocal-totient diagonal upper bound on the unit simplex in dimension 50
-- statement:
--   For radius $N^b$ with $0<b<1/2$, the normalized sum of squared smooth profile values with reciprocal totient weights is at most the integral of the squared profile over the unit simplex plus $O(1/D_0)$.
-- source:
--   Adapted from Axiom Math, PrimeGapsLib (Apache 2.0), ArithmeticFunction/LYTransform, ForMathlib/NumberTheory and Gap246/Sieve/S1. https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477

import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open scoped PrimeGaps

theorem Gaps246.unit_diagonal_upper_50 (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (G : EuclideanSpace ℝ (Fin 50) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) G)
    (hs : Function.support G ⊆ 𝓡 50) :
    ∃ A T : ℝ, ∀ N : ℕ, T ≤ (N : ℝ) →
      PG246Weights.diagonalMass 50 N 0 (2*b) 0 G ≤
        PG246Weights.scale 50 N 0 (2*b) * (∫ x in 𝓡 50, (G x) ^ 2) +
        A * PG246Weights.scale 50 N 0 (2*b) / D₀ (N : ℝ) := by sorry
