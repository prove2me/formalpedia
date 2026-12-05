-- Prove2me | Theorems.hex_9b.hex_c9.Thm_Nonadditivity_MaskIncrement_entropy_of_erase
-- name    : Nonadditivity.MaskIncrement.entropy_of_erase
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:19:14.601143+00:00
-- url     : https://prove2.me/theorems/9bc9ceff-b4f9-51e3-851c-5e9b0b3aa5d1
-- title:
--   Entropy of erase (Mask Increment)
-- statement:
--   When uniform unitary averaging sends the input to an invariant reference state, the relative entropy to that state equals the increase in von Neumann entropy.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskIncrement.lean#L20-L49

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_4a.hex_56.Def_CapacityGap_Collision
import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.BigOperators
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nonadditivity.MaskIntersection
end Nonadditivity.MaskIntersection

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! Umegaki relative entropy of nested erasures is their actual difference
of von Neumann entropies. All logs are evaluated spectrally with log 0 = 0. -/

open Nonadditivity
open Entropy Channels Affinity
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.MaskIncrement.entropy_of_erase {G : Type*} [Fintype G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (a b : DensityMatrix d)
    (hb : (KrausChannel.uniformUnitary U).map a.matrix = b.matrix)
    (hf : ∀ y, Collision.translate U y b.matrix = b.matrix) :
    relativeEntropy a b = b.vonNeumann - a.vonNeumann := by sorry
