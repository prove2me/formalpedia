-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.wide_width_scale
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:13:15.257645+00:00
-- url     : https://prove2.me/submissions/7711ac0f-ac11-43ca-a5e7-851c325dedd3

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

noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- The defining lower bound on the square root of the selected width. -/
theorem sharp_width_lower {p b : ℕ} (hb : 2*sharpHalfWidth p ≤ b) :
    128*Real.log p / sharpShortfall p ≤ Real.sqrt b := by
  apply Real.le_sqrt_of_sq_le
  have h := Nat.le_ceil ((128*Real.log p/sharpShortfall p)^2/2)
  have h' : 2*(sharpHalfWidth p:ℝ) ≤ b := by exact_mod_cast hb
  dsimp only [sharpHalfWidth] at h'
  linarith only [h,h']



end Nonadditivity.DeterministicCatalogue

end

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

theorem solution {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hb : 2*sharpHalfWidth p ≤ b) :
    (p:ℝ)*(Real.log p)^18 ≤ b ∧ p ≤ b ∧ 400 ≤ b := by
  let ℓ := Real.log (p:ℝ)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; linarith
  have w := sharp_width_lower hb
  have ident : 128*ℓ/sharpShortfall p = (Real.sqrt p*ℓ^9) * (128*(10^6:ℝ)^8) := by
    rw [sharpShortfall,div_eq_mul_inv,inv_inv]; dsimp [ℓ]; ring
  rw [ident] at w
  have root : Real.sqrt p*ℓ^9 ≤ Real.sqrt b :=
    (le_mul_of_one_le_right (by positivity) (by norm_num)).trans w
  have bound := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt p*ℓ^9) root 2
  rw [mul_pow,Real.sq_sqrt hp.le,←pow_mul,Real.sq_sqrt (Nat.cast_nonneg b)] at bound
  have pb : p ≤ b := by
    exact_mod_cast (le_mul_of_one_le_right hp.le (one_le_pow₀ hℓ (n:=18))).trans bound
  refine ⟨bound,pb,le_trans ?_ pb⟩
  have sq := Real.pow_div_factorial_le_exp (Real.log (p:ℝ)) (by linarith only [big]) 2
  rw [Real.exp_log hp] at sq
  exact_mod_cast (show 400 ≤ (p:ℝ) by
    norm_num [Nat.factorial] at sq
    nlinarith only [sq, pow_le_pow_left₀ (by norm_num : 0≤(336:ℝ)) big 2])
