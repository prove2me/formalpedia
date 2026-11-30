-- Prove2me | Theorems.hex_de.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_interior_secZero_e428ab02d4ba
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_interior_secZero_e428ab02d4ba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:59.65814+00:00
-- url     : https://prove2.me/theorems/deff1476-913a-5021-a827-35ad3f76ce91
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit interior sec Zero e428ab02d4ba: P2 M Ground Theory Heights  Heights Analytic Limit interior sec Zero e428ab02d4ba
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit interior sec Zero e428ab02d4ba construction uses the P2 M Ground Theory Heights  Heights Analytic Limit interior sec Zero e428ab02d4ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L67-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L67-L109

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_e9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC mInt MIntegrable logNormSec)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W} {L : LocPot W}
  {s : W → W → ℂ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_interior_secZero_e428ab02d4ba {r : ℕ} {m : Fin r → ℕ} {Δ : Fin r → Set W} (hs : IsSection A L s)
    (hsnc : IsSNC A L s m Δ) : interior (secZero L s) = ∅ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«interior_secZero» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_interior_secZero_e428ab02d4ba
