-- Prove2me | Theorems.hex_ea.hex_9a.Thm_AvramDividend_Classical_avram_peskir_continuous_reserve_discounted_clock_budget
-- name    : AvramDividend.Classical.avram_peskir_continuous_reserve_discounted_clock_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:39:09.400136+00:00
-- url     : https://prove2.me/theorems/ea9a85b2-6d68-5416-bea4-b26cf6df04b2
-- title:
--   Discounted continuous controlled reserve budget from the Peskir local time-space formula
-- statement:
--   For the actual Avram post-payment reserve in the continuous-path subclass, represent the dividend increments by an adapted continuous increasing clock V₂ and the reserve by a continuous local martingale with bracket plus two finite-variation clocks. For the discounted test function, assume the one-sided spatial derivative jump on the curve is nonpositive, the averaged discounted derivative dominates the discount rate, the clock integrals are integrable, and the integrated generator contribution is nonpositive. Then the discounted terminal reserve value plus the discounted dividend clock integral is bounded pathwise by the initial value plus a continuous stochastic-integral witness. The theorem retains the occupation-zero identity and curve local time. This supplies the continuous finite-variation portion of the Avram Proposition 4(i) verification argument; dividend jumps and general Lévy jumps are excluded by the continuity hypothesis.
-- source:
--   Avram, Palmowski and Pistorius (2007), Proposition 4(i), Section 5.4; PeskirShiryaev.LocalTime.LT.curve_formula_strong (5b72f740-73ea-4c4d-8ba4-20d2e70c6196); AvramDividend.Classical.postPaymentReserve_cadlag_adapted (a2763475-d54e-4660-aa60-6ec74b85deb7).

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem AvramDividend.Classical.avram_peskir_continuous_reserve_discounted_clock_budget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [P.IsComplete]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (U M : ℝ≥0 → Ω → ℝ)
    (hU : U = fun t ω => x + X.X t ω - rightLimit D t ω)
    (hUc : ∀ ω, Continuous (fun t => U t ω))
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 →
      MeasurableSet[𝓕.rightCont 0] N)
    (Q V₁ V₂ : IncreasingClock Ω)
    (hMQ : HasBracket P 𝓕.rightCont M Q)
    (hV₁ : Adapted 𝓕.rightCont V₁.value)
    (hV₂ : Adapted 𝓕.rightCont V₂.value)
    (hDclock : ∀ t ω, V₂.value t ω = rightLimit D t ω - rightLimit D 0 ω)
    (hdec : ∀ᵐ ω ∂P, ∀ t, U t ω = U 0 ω + M t ω + V₁.value t ω - V₂.value t ω)
    (c : ℝ≥0 → ℝ) (hc : RegularCurve c) (w : ℝ → ℝ)
    (sd : SideDerivatives c (fun t y => Real.exp (-(q * (t : ℝ))) * w y))
    (hKink : ∀ t, sd.fxPlus t (c t) ≤ sd.fxMinus t (c t))
    (hGrad : ∀ (t : ℝ≥0) ω, Real.exp (-(q * (t : ℝ))) ≤ sd.spaceAverage t (U t ω))
    (hDisc : ClockIntegrable P V₂ (fun t _ => Real.exp (-(q * (t : ℝ)))))
    (hDer : ClockIntegrable P V₂ (fun s ω => sd.spaceAverage s (U s ω)))
    (hGen : ∀ᵐ ω ∂P, ∀ t,
      clockIntegral (timeClock Ω) (fun s v => sd.timeAverage s (U s v)) t ω +
      clockIntegral V₁ (fun s v => sd.spaceAverage s (U s v)) t ω +
      (1 / 2 : ℝ) * clockIntegral Q (fun s v => sd.secondOff s (U s v)) t ω ≤ 0) :
    ∃ (L : IncreasingClock Ω) (J : ℝ≥0 → Ω → ℝ),
      HasCurveLocalTime P 𝓕.rightCont U Q c L ∧
      (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P 𝓕.rightCont M Q (fun s ω => sd.spaceAverage s (U s ω)) J ∧
      (∀ᵐ ω ∂P, ∀ t,
        clockIntegral Q (fun s v => if U s v = c s then 1 else 0) t ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ≥0),
        Real.exp (-(q * (t : ℝ))) * w (U t ω) +
          clockIntegral V₂ (fun s _ => Real.exp (-(q * (s : ℝ)))) t ω
          ≤ w (U 0 ω) + J t ω) := by sorry
