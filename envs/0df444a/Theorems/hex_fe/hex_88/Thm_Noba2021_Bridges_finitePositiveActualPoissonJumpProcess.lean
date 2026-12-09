-- Prove2me | Theorems.hex_fe.hex_88.Thm_Noba2021_Bridges_finitePositiveActualPoissonJumpProcess
-- name    : Noba2021.Bridges.finitePositiveActualPoissonJumpProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:40.687814+00:00
-- url     : https://prove2.me/theorems/fe881bbb-a401-535b-b811-4368adffc4b9
-- title:
--   Actual finite positive Poisson jump process and its first mark pair
-- statement:
--   Construct the Lévy jump process with exact characteristic exponent, zero path before its first mark, and the independent exponential and normalized mark law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveActualPoissonJumpProcess (ν : Measure ℝ) (hν : ν (Ioi 0)<⊤) (hν₀ : 0<ν (Ioi 0)) :
    let lam := ν.restrict (Ioi 0)
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      ∃ (Q : Measure Ω) (J : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure Q ∧
        IsLevyProcess J Q ∧ (∀ t, Measurable (J t)) ∧
        (∀ t ξ, charFun (Q.map (J t)) ξ = Complex.exp
          (((t:ℝ):ℂ)*(∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂ν))) ∧
        let τ (ω : Ω) := firstAbove J 0 ω
        let T (ω : Ω) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
        let L (ω : Ω) := J ((τ ω).untopD 0) ω
        (∀ᵐ ω ∂Q, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω ∧
          ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → J t ω=0) ∧
        AEMeasurable T Q ∧ AEMeasurable L Q ∧
        Q.map (fun ω => (T ω,L ω)) = (expMeasure (lam univ).toReal).prod ((lam univ)⁻¹ • lam) := by sorry
