-- Prove2me | Definitions.hex_b2.hex_77.Def_CapacityGap_ListMoment
-- name    : CapacityGap_ListMoment
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:57:23.352372+00:00
-- url     : https://prove2.me/theorems/b277a9d0-6e63-5e76-839a-59cde0e9be9e
-- title:
--   Fourier attenuation for uniform fixed-size lists
-- statement:
--   The second channel reveals a uniform list at each coordinate. Averaging the
--   squared Fourier coefficient of that list counts one-point and two-point
--   inclusions separately.
--
--   Conditional normalized Fourier amplitude of the list at one site.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ListMoment.lean

import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nonadditivity.MaskedPurity
end Nonadditivity.MaskedPurity

/-! # Fourier attenuation for uniform fixed-size lists

The second channel reveals a uniform list at each coordinate. Averaging the
squared Fourier coefficient of that list counts one-point and two-point
inclusions separately. -/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix
open Finset

namespace Nonadditivity.ListMoment

variable {A : Type*} [Fintype A] [DecidableEq A]







/-- Conditional normalized Fourier amplitude of the list at one site. -/
def coefficient {p : ℕ} [NeZero p] (h : ℕ) (H : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  (∑ y ∈ H, ZMod.stdAddChar (a*y)) / (h : ℂ)







end Nonadditivity.ListMoment


