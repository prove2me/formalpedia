-- Prove2me | Theorems.hex_e7.hex_4d.Thm_rogozinActualRealLadderExponentFromComplexV1
-- name    : rogozinActualRealLadderExponentFromComplexV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:01:27.484724+00:00
-- url     : https://prove2.me/theorems/e74d033a-f8a8-58cb-ab02-ae5128c68d6a
-- title:
--   Real killed ladder transform and boundary limit from the complex exponent
-- statement:
--   For the actual killed inverse-ladder transform, restrict a continuous complex Laplace exponent to the nonnegative real quadrant. The real parts give the actual real exponential transform, and converge at zero time-discount as the positive time-discount tends to zero.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4 and Proposition 7.13

import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem rogozinActualRealLadderExponentFromComplexV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k a b))
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => k ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let K (a b : ℝ) := (k (a:ℂ) (b:ℂ)).re
    (∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Real.exp (-a*((t.untopD 0 : NNReal):ℝ) -
          b*runningMaximum X (t.untopD 0) w) ∂P) = Real.exp (-(r:ℝ)*K a b)) ∧
    (∀ b : ℝ, 0 ≤ b → Tendsto (fun a => K a b) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (K 0 b))) := by sorry
