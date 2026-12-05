-- Prove2me | Theorems.hex_19.hex_33.Thm_Nonadditivity_DualMask_conditional_eq
-- name    : Nonadditivity.DualMask.conditional_eq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:31.49143+00:00
-- url     : https://prove2.me/theorems/1933ec54-71d2-5100-8948-f7108fac2fe2
-- title:
--   The actual conditional Kraus channel is the uniform twirl on the
-- statement:
--   The actual conditional Kraus channel is the uniform twirl on the
--   symplectic annihilator of the retained coordinates.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/DualMask.lean#L110-L129

import Definitions.hex_2e.hex_5b.Def_CapacityGap_DualMask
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

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/

open Nonadditivity
open Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

omit [Nonempty d] in

theorem Nonadditivity.DualMask.conditional_eq {m : ℕ} (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (X : Representation B d) (mask : Fin m → Bool)
    (b : Matrix d d ℂ) :
    (MaskAction.conditionalChannel mask (displacement B ha hn X)).map b =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ • ∑ z : B.orthogonal (retained mask),
      X.W z.val * b * (X.W z.val)ᴴ := by sorry
