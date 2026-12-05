-- Prove2me | Definitions.hex_a4.hex_a0.Def_CapacityGap_ColorGeometry
-- name    : CapacityGap_ColorGeometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:19.178513+00:00
-- url     : https://prove2.me/theorems/a4a0d0f4-94a5-5389-a7b5-00b9e93f3239
-- title:
--   The core, Fourier words and fresh queries use exactly the coordinates of the list-recovery event
-- statement:
--   The core, Fourier words and fresh queries use exactly the coordinates of the list-recovery event.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ColorGeometry.lean

import Definitions.hex_56.hex_82.Def_CapacityGap_BlockGeometry
import Definitions.hex_ef.hex_cf.Def_CapacityGap_ResidualWords
import Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e9.hex_67.Def_CapacityGap_RegularMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The core, Fourier words and fresh queries use exactly the coordinates of the list-recovery event. -/
noncomputable section
namespace Nonadditivity.ColorGeometry
open Finset RandomForm SchurProjection SchurRectangle PhysicalSprinkling RegularMasks
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

def coords (a : Fin m → Fin 4) (c : Fin 4) : Fin (positions a c).card ↪ Fin m :=
  ((positions a c).orderEmbOfFin rfl).toEmbedding

theorem range_coords (a : Fin m → Fin 4) (c : Fin 4) : Set.range (coords a c) = (positions a c : Set (Fin m)) :=
  (positions a c).range_orderEmbOfFin rfl

theorem color_at (a : Fin m → Fin 4) (c : Fin 4) (i) : a (coords a c i)=c :=
  (mem_filter.mp ((positions a c).orderEmbOfFin_mem rfl i)).2

theorem away (a : Fin m → Fin 4) {c d : Fin 4} (h : c≠d) (i j) : coords a c i≠coords a d j :=
  fun e => h ((color_at a c i).symm.trans ((congrArg a e).trans (color_at a d j)))

theorem span (a : Fin m → Fin 4) (c : Fin 4) : coreSpan (K:=ZMod p) (coords a c) =
    CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (positions a c) := by
  rw [coreSpan_eq]
  congr 1
  ext i
  simpa using Set.ext_iff.mp (range_coords a c) i

theorem core_positions (b c : Fin m → Bool) : positions (color b c) 0=sites b := by
  ext i
  cases h : b i <;> cases h' : c i <;> simp [positions,sites,color,h,h']









end Nonadditivity.ColorGeometry


