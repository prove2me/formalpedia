-- Prove2me | Theorems.hex_49.hex_1c.Thm_Nonadditivity_SMFiniteBin_spectral_test
-- name    : Nonadditivity.SMFiniteBin.spectral_test
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:19.448237+00:00
-- url     : https://prove2.me/theorems/491c0609-736a-57b8-b719-484e6829aedb
-- title:
--   Sharp finite acceptance and packing for a physical bin test
-- statement:
--   Sharp finite acceptance and packing for a physical bin test. Choosing an
--   offset at least as good as its mean gives a single effect on the input space.
--   A zero eigenvalue of either state contributes no positive spectral-pair mass.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteBin.lean#L27-L144

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite single-coordinate tests on the original mask, in bits. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.SMFiniteBin.spectral_test {J : Type*} [Fintype J] (T : KrausChannel d d J) (a : DensityMatrix d)
    {K ω D : ℝ} (hK : 0 < K) (hω : 0 < ω)
    (hfix : ∀ z, Commute (T.output a).matrix (T.kraus z)) (dom : a.matrix ≤ D • (T.output a).matrix) :
    let b := T.output a
    ∃ L : Mat d, 0 ≤ L ∧ L ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      T.map L ≤ K⁻¹ • (1 : Mat d) ∧
      (∀ X : Mat d, Commute a.matrix X → Commute b.matrix X → Commute L X) ∧
      (2:ℝ)^(-ω) * (matchProb a b K ω)^2 ≤ (a.matrix*L).trace.re := by sorry
