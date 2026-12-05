-- Prove2me | Theorems.hex_da.hex_0e.Thm_Nonadditivity_MaskedPurity_entropyFromMaskedCoefficients
-- name    : Nonadditivity.MaskedPurity.entropyFromMaskedCoefficients
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:38.217026+00:00
-- url     : https://prove2.me/theorems/da0ee0f7-86a5-550e-b487-9330dfdfead4
-- title:
--   A family of actual conditional density matrices with the Weyl mask
-- statement:
--   A family of actual conditional density matrices with the Weyl mask
--   action has its mean entropy deficit bounded by the radial moment.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/MaskedPurity.lean#L58-L87

import Definitions.hex_11.hex_bf.Def_CapacityGap_Moment
import Definitions.hex_de.hex_0f.Def_CapacityGap_Tilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional entropy of physical states from their surviving Weyl coefficients. -/

open Nonadditivity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

theorem Nonadditivity.MaskedPurity.entropyFromMaskedCoefficients {m : ℕ} (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) (σ : (Fin m → Bool) → DensityMatrix d)
    (support : V → Finset (Fin m))
    (hmask : ∀ b i, ((σ b).matrix * W i).trace =
      if ∀ j ∈ support i, b j = true then (ρ.matrix * W i).trace else 0)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hmoment : (∑ i, w ^ (support i).card * Complex.normSq (ρ.matrix * W i).trace) ≤ Real.exp R) :
    (∑ b, Tilt.maskMass v b * (Real.log (Fintype.card d) - (σ b).vonNeumann)) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by sorry
