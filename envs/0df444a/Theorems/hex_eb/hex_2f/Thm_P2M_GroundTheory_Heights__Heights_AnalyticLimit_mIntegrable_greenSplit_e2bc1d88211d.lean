-- Prove2me | Theorems.hex_eb.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_greenSplit_e2bc1d88211d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_greenSplit_e2bc1d88211d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:05.684131+00:00
-- url     : https://prove2.me/theorems/eb2f25e1-2f5f-5f49-9bb6-7b06046db9cb
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Integrable green Split e2bc1d88211d: P2 M Ground Theory Heights  Heights Analytic Limit m Integrable green Split e2bc1d88211d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Integrable green Split e2bc1d88211d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Integrable green Split e2bc1d88211d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L125-L139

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_greenSplit_e2bc1d88211d [CompactSpace W] [T2Space W] {r : ℕ} {m : Fin r → ℕ}
    {Δ : Fin r → Set W} (hL : IsPotential A L) (hs : IsSection A L s) (hsnc : IsSNC A L s m Δ)
    {ε : ℝ} (hε : 0 < ε) (Φ : Fin e → LocPot W) (hΦ : ∀ i, IsPotential A (Φ i)) :
    MIntegrable A Φ (greenSplit L s ε) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mIntegrable_greenSplit» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_greenSplit_e2bc1d88211d
