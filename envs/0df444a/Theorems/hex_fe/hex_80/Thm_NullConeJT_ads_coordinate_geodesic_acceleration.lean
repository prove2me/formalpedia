-- Prove2me | Theorems.hex_fe.hex_80.Thm_NullConeJT_ads_coordinate_geodesic_acceleration
-- name    : NullConeJT.ads_coordinate_geodesic_acceleration
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:02:57.939913+00:00
-- url     : https://prove2.me/theorems/fe800e55-476a-5c22-ae2d-b1ef9b3adda8
-- title:
--   JT gravity §2.1 — Geodesic directions of the AdS₂ strip
-- statement:
--   In the AdS$_2$ chart of Eq. (2.3), compute the contraction $A^a(v)=\Gamma^a_{bc}v^bv^c$ from the diagonal coframe metric and its spatial derivative. Its components are $(2\tan\sigma\,v^0v^1,\tan\sigma\,[(v^0)^2+(v^1)^2])$. For the constant coordinate velocities $(1,1)$, $(1,-1)$, and $(0,1)$ the connection acceleration is parallel to the velocity. This verifies the unparametrized geodesic condition for the two straight incoming rays and the constant-time corner-joining curve in these coordinates.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.3), null generators and the corner-joining slice. https://arxiv.org/html/2611.34924v1#S2.E3

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open NullConeJT

theorem NullConeJT.ads_coordinate_geodesic_acceleration (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS)
    (cornerDomain : σS < Real.pi / 2) :
    let e0 : OneForm := fun p => (L / Real.cos p.2, 0)
    let e1 : OneForm := fun p => (0, L / Real.cos p.2)
    let basis : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
    let g := fun (s : ℝ) (a b : Fin 2) => metric e0 e1 (0, s) (basis a) (basis b)
    let inverse := fun (s : ℝ) (a b : Fin 2) => if a = b then (g s a a)⁻¹ else 0
    let metricPartial := fun (s : ℝ) (a b c : Fin 2) => if a = 0 then 0 else deriv (fun t => g t b c) s
    let gamma := fun (s : ℝ) (a b c : Fin 2) =>
      (1/2) * (∑ d : Fin 2, inverse s a d * (metricPartial s b d c + metricPartial s c d b - metricPartial s d b c))
    let accel := fun (s : ℝ) (v : Fin 2 → ℝ) (a : Fin 2) =>
      ∑ b : Fin 2, ∑ c : Fin 2, gamma s a b c * v b * v c
    ∀ s, |s| < Real.pi / 2 →
      (∀ v : Fin 2 → ℝ, accel s v 0 = 2 * Real.tan s * v 0 * v 1 ∧
        accel s v 1 = Real.tan s * (v 0 ^ 2 + v 1 ^ 2)) ∧
      (∀ i : Fin 2, accel s ![1, 1] i = (2 * Real.tan s) * (![1, 1] : Fin 2 → ℝ) i ∧
        accel s ![1, -1] i = (-2 * Real.tan s) * (![1, -1] : Fin 2 → ℝ) i ∧
        accel s ![0, 1] i = Real.tan s * (![0, 1] : Fin 2 → ℝ) i) := by sorry
