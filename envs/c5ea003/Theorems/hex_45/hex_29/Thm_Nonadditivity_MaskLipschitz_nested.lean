-- Prove2me | Theorems.hex_45.hex_29.Thm_Nonadditivity_MaskLipschitz_nested
-- name    : Nonadditivity.MaskLipschitz.nested
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:38.608906+00:00
-- url     : https://prove2.me/theorems/452989f5-3582-5a39-9208-66d27c02310c
-- title:
--   Nested (Mask Lipschitz)
-- statement:
--   For nested retained masks, the output entropy difference lies between zero and the number of differing coordinates times the natural logarithm of the field size.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskLipschitz.lean#L71-L98

import Definitions.hex_41.hex_b4.Def_CapacityGap_ExteriorTwirl
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.MaskChains
end Nonadditivity.MaskChains

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! One retained coordinate changes the physical deficit by between zero
and log p nats, since forgetting it averages just p conjugate states. -/

open Nonadditivity
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem Nonadditivity.MaskLipschitz.nested {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (ρ : DensityMatrix d)
    (s t : Finset (Fin m)) (hst : s ⊆ t) :
    let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
    0 ≤ S s-S t ∧ S s-S t ≤ ((t.card-s.card : ℕ):ℝ)*Real.log p := by sorry
