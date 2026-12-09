-- Prove2me | Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
-- name    : Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:50:03.77023+00:00
-- url     : https://prove2.me/theorems/f7cef839-3de9-55d7-a635-5564b52dc8cd
-- title:
--   Chapter 8 compatible CompletedCoreWithUsualRisk
-- statement:
--   Use exactly the standard Chapter 8 exponent definition for the same Lévy process construction.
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
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hM : ∀ t, Measurable (X t))
    (S : LevyKhintchineTriple) (hneg : S.levyMeasure (Ici 0)=0)
    (hUBV : ¬ (S.gaussianVariance=0 ∧
        ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂S.levyMeasure < ⊤))
    (hChar : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (L : SpectrallyNegativeLevy P.completion F),
      (∀ᵐ ω ∂P.completion, ∀ t, L.X t ω=X t ω) ∧
      L.c=S.drift ∧ L.σ^2=(S.gaussianVariance:ℝ) ∧ L.ν=S.levyMeasure ∧
      ¬ L.BoundedVariation ∧ Noba2018.Periodic.RiskModel L ∧ Renaud2019.Parisian.UsualRiskModel L := by sorry
