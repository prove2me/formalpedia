-- Prove2me | Theorems.hex_81.hex_68.Thm_Nonadditivity_PhysicalSprinkling_cost
-- name    : Nonadditivity.PhysicalSprinkling.cost
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:44.279872+00:00
-- url     : https://prove2.me/theorems/8168d35a-c808-5d8e-90a7-34194e105c27
-- title:
--   If completing a mask adds at most $r$ coordinates, the change in entropy deficit after adjoining another mask lies between zero and $r\ln p$
-- statement:
--   If completing a mask adds at most $r$ coordinates, the change in entropy deficit after adjoining another mask lies between zero and $r\ln p$.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PhysicalSprinkling.lean#L35-L60

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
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

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/

open Nonadditivity
open Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p










variable (P : System p m d) (ρ : DensityMatrix d)

theorem Nonadditivity.PhysicalSprinkling.cost (core : Mask → Finset (Fin m)) (hcore : ∀ b, sites b ⊆ core b)
    (r : ℕ) (hr : ∀ b, (core b).card-(sites b).card ≤ r) (b c : Mask) :
    let gap := deficit P ρ (joinMask (bits (core b)) c)-deficit P ρ (joinMask b c)
    0 ≤ gap ∧ gap ≤ (r:ℝ)*Real.log p := by sorry
