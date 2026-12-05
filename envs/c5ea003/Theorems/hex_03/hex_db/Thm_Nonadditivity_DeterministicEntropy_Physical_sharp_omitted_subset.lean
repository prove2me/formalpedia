-- Prove2me | Theorems.hex_03.hex_db.Thm_Nonadditivity_DeterministicEntropy_Physical_sharp_omitted_subset
-- name    : Nonadditivity.DeterministicEntropy.Physical.sharp_omitted_subset
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:17:31.693202+00:00
-- url     : https://prove2.me/theorems/03dbe36a-283d-58bb-b264-16c7db1516d0
-- title:
--   Thinning eligible coordinates cannot increase the original total rejection
-- statement:
--   Thinning eligible coordinates cannot increase the original total rejection.
--   The left hand side uses the actual masks of the heterogeneous trial.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueSharpQuery.lean#L60-L90

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
import Definitions.hex_4a.hex_42.Def_CapacityGap_SMFiniteOmittedLaw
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.SMFiniteShift
end Nonadditivity.SMFiniteShift

/-! Normalized sampling of residual rows in a product of different good blocks. -/

open Nonadditivity
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder



variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

theorem Nonadditivity.DeterministicEntropy.Physical.sharp_omitted_subset (C : Mask → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t : ℝ} (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hn : 0<N) (hl1 : l<1)
    (o : Mask → Fin N → ℝ) (ho : ∀ b i, 0≤o b i) :
    average C l t (fun b _ i => o b i)/(N:ℝ) ≤
      (1-l)*∑ j, SMFiniteBin.omittedWeight l j * o j.1 j.2 := by sorry
