-- Prove2me | Theorems.hex_e5.hex_e3.Thm_NullConeGravity_schwarzschild_reflected_cap_joint_phase
-- name    : NullConeGravity.schwarzschild_reflected_cap_joint_phase
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T06:47:19.593738+00:00
-- url     : https://prove2.me/theorems/e5e3286d-5e13-54a8-9e1c-584831d5270c
-- title:
--   Schwarzschild reflected cap-joint phase
-- statement:
--   Fix a spherical constant-time Schwarzschild cap in a regular exterior chart, two radii $a,b>2M$, and Newton constant $G_N>0$. The time reflection $mathcal R(T^{\prime},r,\theta,\phi)=(2T-T^{\prime},r,\theta,\phi)$ is an involution and preserves the metric pairing. Reversing the affine parameter after reflection transports a tangent by $-D\mathcal R$. The resulting future normal and generator are $n_{\rm ref}=-D\mathcal R n$ and $K_{\rm ref}=-D\mathcal R K$. The generator keeps unit Killing energy and has radial slope $-1$. The boost logarithm is unchanged. The reflected outward normal has coefficient $-\epsilon_C$ relative to $n_{\rm ref}$. If $J$ is the fixed-mass spherical joint action between the two radii, $J_{\rm ref}=-J$. For any $\hbar>0$, $e^{iJ_{\rm ref}/\hbar}=\overline{e^{iJ/\hbar}}$ and their product is one.
-- source:
--   https://arxiv.org/html/2611.34924v1#A3.E1 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eq. (A.18), App. C.1 and the reflected gluing in Fig. 30. Schwarzschild round exterior in Prove2Me Trial 78, using the published cap boost and fixed-mass primitive.

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open GeneralRelativity GeneralRelativity.Schwarzschild MeasureTheory Set
open scoped BigOperators

theorem NullConeGravity.schwarzschild_reflected_cap_joint_phase (S : SchwarzschildSpacetime) (T θ φ G orientation a b : ℝ)
    (hM : 0 ≤ S.M) (hθ : Real.sin θ ≠ 0) (hG : 0 < G)
    (ha : 2 * S.M < a) (hb : 2 * S.M < b) :
    let f := S.metricFn
    let reflect := fun (z : Fin 4 → ℝ) (i : Fin 4) => if i = 0 then 2 * T - z i else z i
    let push := fun (v : Fin 4 → ℝ) (i : Fin 4) => if i = 0 then -v i else v i
    let g := fun z v w : Fin 4 → ℝ => ∑ i, ∑ j, S.toCoordinateMetric.g z i j * v i * w j
    let z := fun r : ℝ => ![T, r, θ, φ]
    let K := fun r : ℝ => ![(f r)⁻¹, 1, 0, 0]
    let n := fun r : ℝ => ![(Real.sqrt (f r))⁻¹, 0, 0, 0]
    let Kref := fun r : ℝ => fun i => -push (K r) i
    let nref := fun r : ℝ => fun i => -push (n r) i
    let orientationRef := fun r : ℝ => push (fun i => orientation * n r i) 0 / nref r 0
    let L := fun r : ℝ => Real.log (-g (z r) (n r) (K r))
    let Lref := fun r : ℝ => Real.log (-g (reflect (z r)) (nref r) (Kref r))
    let charge := fun r : ℝ => r^2 / (2 * G)
    let joint := fun r : ℝ => -orientation * L r * deriv charge r
    let jointRef := fun r : ℝ => -orientationRef r * Lref r * deriv charge r
    let action := ∫ r in a..b, joint r
    let actionRef := ∫ r in a..b, jointRef r
    let F := fun r : ℝ => r^2 / 2 * Real.log (f r) - S.M * r -
      2 * S.M^2 * Real.log (r - 2 * S.M)
    let phase := fun ℏ J : ℝ => Complex.exp (Complex.I * ((J / ℏ : ℝ) : ℂ))
    (∀ p, reflect (reflect p) = p) ∧
    (∀ p v w, g (reflect p) (push v) (push w) = g p v w) ∧
    (∀ (curve : ℝ → Fin 4 → ℝ) (v : Fin 4 → ℝ) (s : ℝ),
      (∀ i, HasDerivAt (fun u => curve u i) (v i) (-s)) →
      ∀ i, HasDerivAt (fun u => reflect (curve (-u)) i) (-push v i) s) ∧
    (∀ r > 2 * S.M,
      (0 < nref r 0 ∧ g (reflect (z r)) (nref r) (nref r) = -1 ∧
        ∀ w : Fin 4 → ℝ, w 0 = 0 → g (reflect (z r)) (nref r) w = 0) ∧
      (0 < Kref r 0 ∧ f r * Kref r 0 = 1 ∧ Kref r 1 = -1 ∧
        g (reflect (z r)) (Kref r) (Kref r) = 0) ∧
      orientationRef r = -orientation ∧ Lref r = L r) ∧
    action = orientation / (2 * G) * (F b - F a) ∧
    actionRef = -action ∧
    (∀ ℏ > 0, phase ℏ actionRef = (starRingEnd ℂ) (phase ℏ action) ∧
      phase ℏ action * phase ℏ actionRef = 1) := by sorry
