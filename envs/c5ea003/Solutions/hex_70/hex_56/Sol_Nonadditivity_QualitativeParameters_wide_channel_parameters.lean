-- Prove2me | solution 1 for Nonadditivity.QualitativeParameters.wide_channel_parameters
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:11.502541+00:00
-- url     : https://prove2.me/submissions/9eaa169e-1611-46c5-8b07-b76617093416

import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Finite contact estimates for Lemmas S7 and S9. -/
namespace Nonadditivity.SMContactRates

/-- With the manuscript's interval size, the retention probability is at least one half. -/
theorem retention_half {p : ℕ} (hp : 1 < p) :
    let k : ℝ := Nat.sqrt p
    1/2 ≤ (p-k)/(p+k^2-2*k) := by
  intro k
  have primeSize : (1:ℝ) < p := by exact_mod_cast hp
  have square : k^2 ≤ p := by dsimp only [k]; exact_mod_cast Nat.sqrt_le' p
  have denominator : 0 < (p:ℝ)+k^2-2*k := by nlinarith only [primeSize, sq_nonneg (k-1)]
  apply (le_div_iff₀ denominator).mpr
  linarith only [square]











end Nonadditivity.SMContactRates

/-! Contact parameters for the range of primes in the revised Letter. -/

open Nonadditivity
open Nonadditivity.QualitativeParameters

theorem solution {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    1/2 ≤ Q.l ∧ Q.l ≤ 0.5001 ∧ Q.theta ≤ 0.501*Q.L ∧ 0.999*Real.sqrt p ≤ Q.root := by
  let P : ℝ := p
  let h := Q.root
  have hp : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : p.Prime).pos
  have hl : 336 ≤ Real.log P := Q.L_eq ▸ big
  have h0 : 0 ≤ Real.log P := by linarith
  have expo := Real.pow_div_factorial_le_exp (Real.log P) h0 6
  rw [Real.exp_log hp] at expo
  norm_num [Nat.factorial] at expo
  have mass : 10^10 ≤ P := by nlinarith only [expo,pow_le_pow_left₀ (by norm_num : 0≤(336:ℝ)) hl 6]
  have floorU : h^2 ≤ P := by dsimp [h,P]; rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
  have floorL : P < (h+1)^2 := by dsimp [h,P]; rw [Q.root_eq]; exact_mod_cast Nat.lt_succ_sqrt' p
  have hp' : 0 < h := Q.root_pos
  have hsize : 10000 ≤ h := by
    by_contra! small
    nlinarith only [mass,floorL,mul_pos (by linarith : 0<10000-h) (by linarith : 0<10002+h)]
  have den : 0 < P+h^2-2*h := by nlinarith only [floorU,mul_pos hp' (by linarith : 0<h-2)]
  have retention : Q.l ≤ 0.5001 := by
    rw [Q.l_eq]; apply (div_le_iff₀ den).mpr
    change P-h ≤ 0.5001*(P+h^2-2*h)
    nlinarith only [floorL,mul_nonneg (by linarith : 0≤h-10000) hp'.le,hsize]
  have close : 0.999*Real.sqrt P ≤ h := by
    have r : Real.sqrt P ≤ h+1 := Real.sqrt_le_iff.mpr ⟨by linarith,floorL.le⟩
    linarith only [r,hsize]
  have rootPos := Real.sqrt_pos.mpr hp
  have logs := Real.log_le_log (mul_pos (by norm_num) rootPos) close
  rw [Real.log_mul (by norm_num) rootPos.ne',Real.log_sqrt hp.le] at logs
  have lowLog := Real.log_le_sub_one_of_pos (by norm_num : 0<(0.999:ℝ)⁻¹)
  rw [Real.log_inv] at lowLog
  refine ⟨?_,retention,?_,close⟩
  · rw [Q.l_eq,Q.root_eq]; exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  · rw [Q.theta_eq,Q.L_eq,Real.log_div hp.ne' hp'.ne']
    change Real.log P-Real.log h ≤ 0.501*Real.log P
    linarith only [lowLog,logs,hl]
