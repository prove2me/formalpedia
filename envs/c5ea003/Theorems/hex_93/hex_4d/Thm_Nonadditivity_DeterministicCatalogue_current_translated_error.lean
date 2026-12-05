-- Prove2me | Theorems.hex_93.hex_4d.Thm_Nonadditivity_DeterministicCatalogue_current_translated_error
-- name    : Nonadditivity.DeterministicCatalogue.current_translated_error
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:12:23.835367+00:00
-- url     : https://prove2.me/theorems/934dd631-4518-57b8-8c6b-714a4958a958
-- title:
--   At c=p the cost of translating the test is logarithmic in p
-- statement:
--   At c=p the cost of translating the test is logarithmic in p. The
--   hypothesis is the Gibbs estimate averaged under the normalized query law.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueTrialBudget.lean#L157-L214

import Definitions.hex_32.hex_48.Def_CapacityGap_CatalogueSharpParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

theorem Nonadditivity.DeterministicCatalogue.current_translated_error (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    {meanD old err : ℝ} (hD : meanD ≤ Q.theta/Real.log 2 + 6*(15/Q.L))
    (ho : old ≤ 13/(10^6*Q.L))
    (shift : Real.exp (-Real.log 2*meanD-2*Real.log (1+p)*old) -
      (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(1-err)) :
    err ≤ 1-(2:ℝ)^(-6*(15/Q.L))+27/10^6+5/Real.sqrt p := by sorry
