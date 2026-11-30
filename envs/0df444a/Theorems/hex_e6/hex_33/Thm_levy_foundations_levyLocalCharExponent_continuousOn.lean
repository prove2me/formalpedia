-- Prove2me | Theorems.hex_e6.hex_33.Thm_levy_foundations_levyLocalCharExponent_continuousOn
-- name    : levy_foundations_levyLocalCharExponent_continuousOn
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T20:55:11.331027+00:00
-- url     : https://prove2.me/theorems/e633ab77-a761-4dcd-a425-5317b6413aec
-- title:
--   The Lévy local characteristic exponent is continuous on its domain
-- statement:
--   The Lévy local characteristic exponent is continuous on its domain.
-- source:
--   https://github.com/slink/LeanLevy/blob/7e73fd9b23ad52956ec2756a815889a783131ce4/LeanLevy/Levy/CharacteristicExponent.lean#L248

import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_dd.hex_fc.Def_levy_foundations_localLogGoodDomain
import Definitions.hex_72.hex_e9.Def_levy_foundations_localLogExponent
import Definitions.hex_ce.hex_41.Def_levy_foundations_levyGoodDomain
import Definitions.hex_87.hex_a4.Def_levy_foundations_levyLocalCharExponent

open MeasureTheory Filter Topology
open scoped NNReal

theorem levy_foundations_levyLocalCharExponent_continuousOn
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableAdd₂ E]
    {X : ℝ≥0 → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : LevyFoundations.IsLevyProcess X μ)
    (hX : ∀ t, Measurable (X t)) :
    ContinuousOn (LevyFoundations.levyLocalCharExponent h hX)
      (LevyFoundations.levyGoodDomain h hX) := by sorry
