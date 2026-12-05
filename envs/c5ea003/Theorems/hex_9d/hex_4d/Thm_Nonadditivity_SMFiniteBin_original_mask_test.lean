-- Prove2me | Theorems.hex_9d.hex_4d.Thm_Nonadditivity_SMFiniteBin_original_mask_test
-- name    : Nonadditivity.SMFiniteBin.original_mask_test
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:23:51.966497+00:00
-- url     : https://prove2.me/theorems/9d4dc45f-2a6a-5877-934b-af2c649aa90c
-- title:
--   A normalized finite distribution of original mask/site pairs
-- statement:
--   A normalized finite distribution of original mask/site pairs. The
--   returned effects are fixed by the mask with the tested site restored;
--   their packing is computed by the original mask channel on the same input.
--   The manuscript takes the normalized law in `omitted_probability`. Singular inputs are allowed.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteBin.lean#L229-L311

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

theorem Nonadditivity.SMFiniteBin.original_mask_test {p m : ℕ} [NeZero p] [Nonempty d] {I : Type*} [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K ω : ℝ} (hK : 0 < K) (hω : 0 < ω) (hω1 : ω ≤ 1) :
    let original := fun i => MaskAction.conditionalChannel (mask i) S.U
    let restored := fun i => MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    let a := fun i => (restored i).output ρ
    let b := fun i => (original i).output ρ
    let Δ := ∑ i, w i * ∑ r, pairMass (a i) (b i) r * defect (mismatch (a i) (b i) K r)
    ∃ L : I → Mat d,
      (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (2:ℝ)^(-ω) * (max (1 - 5*Real.sqrt Δ/ω) 0)^2 ≤
        ∑ i, w i * ((a i).matrix * L i).trace.re := by sorry
