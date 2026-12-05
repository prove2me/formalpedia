-- Prove2me | Theorems.hex_ac.hex_94.Thm_Nonadditivity_CoreMaskTwirl_physical_chart
-- name    : Nonadditivity.CoreMaskTwirl.physical_chart
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:32.617905+00:00
-- url     : https://prove2.me/theorems/ac9408bf-0b2f-5967-a267-3f2c0c4810f5
-- title:
--   One physical change of coordinates serves every retained mask over the same completed core
-- statement:
--   One physical change of coordinates serves every retained mask over the same completed core.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CoreMaskTwirl.lean#L66-L100

import Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The physical conditional mask channel in completed-core tensor coordinates. -/

open Nonadditivity
open Nonadditivity.CoreMaskTwirl
open Finset CoreTensor Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (B : LinearMap.BilinForm (ZMod p) V) (S : Submodule (ZMod p) V)
    (U : Submodule (ZMod p) (B.orthogonal S))





variable [Fintype V] [DecidableEq V] {d r s : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

theorem Nonadditivity.CoreMaskTwirl.physical_chart {m : ℕ} [Nonempty d] (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (S : Submodule (ZMod p) (Fin m → ZMod p))
    (hcore : CoreCompletion.radical B S=⊥) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ v, g (X.W v) = (tensor B ha S hc A C).W v) ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=total B S U → ∀ b : Matrix d d ℂ,
        g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
          ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) := by sorry
