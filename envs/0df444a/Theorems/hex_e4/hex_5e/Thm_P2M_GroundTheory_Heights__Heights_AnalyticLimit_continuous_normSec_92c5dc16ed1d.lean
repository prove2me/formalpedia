-- Prove2me | Theorems.hex_e4.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_normSec_92c5dc16ed1d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_normSec_92c5dc16ed1d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:15.980958+00:00
-- url     : https://prove2.me/theorems/e45e17e9-4a0e-45e5-89e9-64170445d3ca
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous norm Sec 92c5dc16ed1d: P2 M Ground Theory Heights  Heights Analytic Limit continuous norm Sec 92c5dc16ed1d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous norm Sec 92c5dc16ed1d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous norm Sec 92c5dc16ed1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L33-L43

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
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
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
variable {D : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_normSec_92c5dc16ed1d {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) :
    Continuous fun z => ‖s z z‖ * Real.exp (-L.φ z z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuous_normSec» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_normSec_92c5dc16ed1d
