-- Prove2me | Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
-- name    : CapacityGap_QueryLaw
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:04.188199+00:00
-- url     : https://prove2.me/theorems/e1e436d5-738f-5d01-86b5-960aa05a5b51
-- title:
--   Joint Bernoulli law of the two masks and a uniformly sampled eligible row
-- statement:
--   Joint Bernoulli law of the two masks and a uniformly sampled eligible row.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QueryLaw.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_aa.hex_6f.Def_CapacityGap_MaskAffinity
import Definitions.hex_5e.hex_fe.Def_CapacityGap_QueryAccounting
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

namespace Nonadditivity.MeanAcceptance
end Nonadditivity.MeanAcceptance

namespace Nonadditivity.MemoryBudget
end Nonadditivity.MemoryBudget

/-! Joint Bernoulli law of the two masks and a uniformly sampled eligible row. -/
noncomputable section
namespace Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool

abbrev Row (C : Mask → Finset (Fin m)) :=
  (b : Mask) × (c : Mask) × {i : Fin m // joinMask (bits (C b)) c i=false}

def weight (C : Mask → Finset (Fin m)) (l t : ℝ) (a : Row C) :=
  (∏ i,bit l (a.1 i))*(∏ i,bit t (a.2.1 i))/(m:ℝ)







end Nonadditivity.QueryLaw


