-- Prove2me | Theorems.hex_ee.hex_c7.Thm_Noba2021_Bridges_finitePositiveJumpCoreCoordinateLaw
-- name    : Noba2021.Bridges.finitePositiveJumpCoreCoordinateLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:33:27.565426+00:00
-- url     : https://prove2.me/theorems/eec788f9-8372-5622-b788-2137e3db0cde
-- title:
--   Construct the negative core and transfer the full original Lévy coordinate law
-- statement:
--   The corrected negative-core triplet has an actual Lévy realization. Joining it independently to the finite positive-jump process reproduces the original law on path coordinates.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_d1.hex_ad.Def_Kyprianou_Ch01_LevyTripletExponentTargeted
import Theorems.hex_5b.hex_a6.Thm_Kyprianou_Ch01_levy_khintchine_process_existsTargetedV2
import Theorems.hex_16.hex_08.Thm_Noba2021_Bridges_actualTripletTargetedAdapter
import Theorems.hex_9a.hex_30.Thm_Noba2021_Bridges_finitePositiveJumpCoreExponent
import Theorems.hex_f4.hex_88.Thm_Noba2021_Bridges_independentLevySumCoordinateLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveJumpCoreCoordinateLaw {Ω Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (M : Model P F) (R : Measure Ξ) [IsProbabilityMeasure R]
    (hfin : M.ν (Ioi 0) < ⊤)
    (J : ℝ≥0 → Ξ → ℝ) (hJ : IsLevyProcess J R) (hJm : ∀ t, Measurable (J t))
    (hJc : ∀ t ξ, charFun (R.map (J t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂M.ν))) :
    ∃ (Λ : Type) (mΛ : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := mΛ
      ∃ (Q : Measure Λ) (Y : ℝ≥0 → Λ → ℝ) (S : LevyKhintchineTriple), IsProbabilityMeasure Q ∧
        IsLevyProcess Y Q ∧ (∀ t, Measurable (Y t)) ∧
        S.levyMeasure=M.ν.restrict (Iio (0:ℝ)) ∧ S.gaussianVariance=M.σ2 ∧
        S.drift=M.γ-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂M.ν) ∧
        (∀ t ξ, charFun (Q.map (Y t)) ξ =
          Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) ∧
        P.map (fun ω t => M.X t ω)=
          (Q.prod R).map (fun p : Λ × Ξ => fun t => Y t p.1+J t p.2) := by sorry
