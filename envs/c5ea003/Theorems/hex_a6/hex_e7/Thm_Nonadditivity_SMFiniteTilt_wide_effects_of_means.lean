-- Prove2me | Theorems.hex_a6.hex_e7.Thm_Nonadditivity_SMFiniteTilt_wide_effects_of_means
-- name    : Nonadditivity.SMFiniteTilt.wide_effects_of_means
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:09.76255+00:00
-- url     : https://prove2.me/theorems/a6e77802-6dc9-5723-b1d3-1c3db0366e8d
-- title:
--   The actual one-site effects supplied by near-contact collision and divergence
-- statement:
--   The actual one-site effects supplied by near-contact collision and divergence.
--   All averages use the same mask law and the same quantum input.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWideTiltBin.lean#L10-L81

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.SMFiniteContact
end Nonadditivity.SMFiniteContact

namespace Nonadditivity.SMPhysicalSecants
end Nonadditivity.SMPhysicalSecants

/-! The finite spectral-defect budget for the revised original-mask tests. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

theorem Nonadditivity.SMFiniteTilt.wide_effects_of_means {p m : ℕ} [NeZero p] {d I : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K x ω : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hω : 0 < ω) (hω' : ω ≤ 1)
    (width : 125*x ≤ ω^4)
    (collisionMean : (∑ i, w i * (collision
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ) / K)) ≤ 1+7*x)
    (divergenceMean : Real.logb 2 K-2*x ≤ ∑ i,w i*(relativeEntropy
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ)/Real.log 2)) :
    let original i := MaskAction.conditionalChannel (mask i) S.U
    let restored i := MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    ∃ L : I → Mat d, (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (∑ i, w i*(1-(((restored i).output ρ).matrix * L i).trace.re)) ≤ 3*ω := by sorry
