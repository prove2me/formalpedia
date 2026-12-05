-- Prove2me | Definitions.hex_c1.hex_4a.Def_CapacityGap_PhysicalSprinkling
-- name    : CapacityGap_PhysicalSprinkling
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:10:17.918808+00:00
-- url     : https://prove2.me/theorems/c14a8080-a900-510c-9bc0-edbbaf7a8be2
-- title:
--   Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
-- statement:
--   Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
--   input. The core can depend on the first mask.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PhysicalSprinkling.lean

import Definitions.hex_bf.hex_dc.Def_CapacityGap_EntropyTwirl
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_41.hex_b4.Def_CapacityGap_ExteriorTwirl
import Definitions.hex_12.hex_9e.Def_CapacityGap_SprinkledMask
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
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

namespace Nonadditivity.EnlargedContact
end Nonadditivity.EnlargedContact

namespace Nonadditivity.MaskChains
end Nonadditivity.MaskChains

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskLipschitz
end Nonadditivity.MaskLipschitz

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p

def sites (b : Mask) := univ.filter fun i => b i=true
def bits (s : Finset (Fin m)) : Mask := fun i => decide (i∈s)


theorem sites_bits (a : Finset (Fin m)) : sites (bits a)=a := by ext i; simp [bits,sites]


structure System (p m : ℕ) (d : Type*) [NeZero p] [Fintype d] [DecidableEq d] where
  U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)
  W : (Fin m → ZMod p) → Matrix d d ℂ
  card : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2
  orth : ∀ v w, ((W v)ᴴ*W w).trace = if v=w then (Fintype.card d:ℂ) else 0
  conj : ∀ y v, (U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ) =
    ZMod.stdAddChar (∑ i, y i*v i) • W v
  mul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧ (U y : Matrix d d ℂ)*U z=c • (U (y+z):Matrix d d ℂ)

variable (P : System p m d) (ρ : DensityMatrix d)
def state (b : Mask) := (MaskAction.conditionalChannel b P.U).output ρ
def deficit (b : Mask) := Real.log (Fintype.card d)-(state P ρ b).vonNeumann









end Nonadditivity.PhysicalSprinkling


