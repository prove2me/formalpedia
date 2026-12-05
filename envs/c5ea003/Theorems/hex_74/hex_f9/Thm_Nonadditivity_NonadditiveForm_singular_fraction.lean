-- Prove2me | Theorems.hex_74.hex_f9.Thm_Nonadditivity_NonadditiveForm_singular_fraction
-- name    : Nonadditivity.NonadditiveForm.singular_fraction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:20:30.426836+00:00
-- url     : https://prove2.me/theorems/74f97ce1-93e3-5b5a-bf56-3730d53bb9de
-- title:
--   Counting only nonzero radical vectors gives the manuscript's singular
-- statement:
--   Counting only nonzero radical vectors gives the manuscript's singular
--   fraction \(p/(p^2-1)\) in every positive even dimension.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveForm.lean#L9-L78

import Definitions.hex_19.hex_fb.Def_CapacityGap_ChartCore
import Definitions.hex_6f.hex_fa.Def_CapacityGap_CoreCompletion
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

open Nonadditivity
open Finset
open scoped Classical

theorem Nonadditivity.NonadditiveForm.singular_fraction {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (even : Even m) (two : (2 : ZMod p) ≠ 0) :
    ((ChartCore.singular (ZMod p) m).card : ℝ) /
      Fintype.card (RandomForm.UpperPairs (Fin m) → ZMod p) ≤ (p : ℝ) / ((p : ℝ)^2 - 1) := by sorry
