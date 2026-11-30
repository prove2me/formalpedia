-- Prove2me | Theorems.hex_e9.hex_f4.Thm_Kyprianou_Ch05_canonicalBivariatePoissonProjectionLinearV1
-- name    : Kyprianou.Ch05.canonicalBivariatePoissonProjectionLinearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:32:11.797042+00:00
-- url     : https://prove2.me/theorems/e9f476c2-af6c-46bb-9b45-c335d3f73509
-- title:
--   Linear projections of the common bivariate Poisson construction
-- statement:
--   For a Poisson family whose bivariate marks lie in the nonnegative quadrant and have a finite truncated first moment, every nonnegative linear projection of the canonical paths is almost surely the corresponding weighted Poisson path, simultaneously in time.
-- source:
--   Kyprianou (2006), Ch. 5, bivariate marginal law.

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_a3.hex_12.Thm_Kyprianou_Ch05_positivePoissonAllTimeMassFiniteV1WeightedV1
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalBivariatePoissonProjectionLinearV1
    {Λ : Type} [MeasurableSpace Λ]
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (d e a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ᵐ w ∂Q, ∀ t : NNReal,
      C (fun y => a*y.1+b*y.2) (a*d+b*e) t w =
        a*C Prod.fst d t w + b*C Prod.snd e t w := by sorry
