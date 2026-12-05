-- Prove2me | Theorems.hex_7c.hex_cd.Thm_Nonadditivity_MaskCore_projective_twirl_commutes
-- name    : Nonadditivity.MaskCore.projective_twirl_commutes
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:18:38.582595+00:00
-- url     : https://prove2.me/theorems/7ccdf57f-60c9-5da3-aeca-dc36a1ce4301
-- title:
--   A projective finite group average commutes with every Kraus operator,
-- statement:
--   A projective finite group average commutes with every Kraus operator,
--   including on states with nontrivial kernel.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskWindow.lean#L13-L43

import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Nonadditivity
open Nonadditivity.MaskCore
open Channels Entropy
open scoped Matrix MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem Nonadditivity.MaskCore.projective_twirl_commutes {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (a : DensityMatrix d) (y : G) :
    Commute ((KrausChannel.uniformUnitary U).output a).matrix
      ((KrausChannel.uniformUnitary U).kraus y) := by sorry
