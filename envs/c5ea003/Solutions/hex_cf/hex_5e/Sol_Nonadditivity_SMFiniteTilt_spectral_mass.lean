-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.spectral_mass
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:02.896356+00:00
-- url     : https://prove2.me/submissions/70ce12f4-170f-4bf0-91cc-f24ac0fd363f

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_68.hex_b4.Def_CapacityGap_SMFiniteTiltMatrix
import Theorems.hex_14.hex_4d.Thm_Nonadditivity_Collision_bin_filter_map

/-! Spectral moments of the full displacement average. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Matrix Channels
open scoped Matrix MatrixOrder ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]
local notation "Mat" => Matrix d d ℂ

theorem solution (U : G → unitary Mat)
    (hm : ∀ y z X, Collision.translate U y (Collision.translate U z X) = Collision.translate U (y+z) X)
    (X : Mat) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) :
    ∑ i, X i i * (f (b i) : ℂ) = ∑ i, (b i : ℂ) * (f (b i) : ℂ) := by
  have square (g : ℝ → ℝ) :
      ∑ i, X i i * (g (b i) : ℂ)^2 = ∑ i, (b i : ℂ) * (g (b i) : ℂ)^2 := by
    let B := Matrix.diagonal (fun i => (g (b i):ℂ))
    have h := Collision.bin_filter_map U hm X b href g id X
    change (KrausChannel.uniformUnitary U).map (B*X*B) = B * (KrausChannel.uniformUnitary U).map X * B at h
    have tr := congrArg Matrix.trace h
    rw [KrausChannel.trace_map,href] at tr
    have ftrace (A : Mat) : (B*A*B).trace = ∑ i, A i i * (g (b i):ℂ)^2 := by
      change (∑ i, (B*A*B) i i) = _
      simp only [B,Matrix.mul_diagonal,Matrix.diagonal_mul]
      exact sum_congr rfl fun i _ => by ring
    simpa only [ftrace,Matrix.diagonal_apply_eq] using tr
  have pos := square (fun x => (f x + 1)/2)
  have neg := square (fun x => (f x - 1)/2)
  have eq := congrArg₂ (· - ·) pos neg
  simpa only [← Finset.sum_sub_distrib,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_ofNat,← mul_sub,
    show ∀ t : ℂ, ((t+1)/2)^2-((t-1)/2)^2=t by intro t; ring] using eq
