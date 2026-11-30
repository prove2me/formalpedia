-- Prove2me | Theorems.hex_e2.hex_cd.Thm_GlobalTheory_OrbitTerms_markedBound_bounds
-- name    : GlobalTheory.OrbitTerms.markedBound_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:25.100925+00:00
-- url     : https://prove2.me/theorems/e2cd029d-2c5d-5ea1-84bd-5c221da56b74
-- title:
--   Orbit Terms: marked Bound bounds
-- statement:
--   The Orbit Terms construction uses the marked Bound bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ParameterInequalitiesGood.lean#L11-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ParameterInequalitiesGood.lean#L11-L65

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParameterInequalitiesGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.OrbitTerms

theorem GlobalTheory.OrbitTerms.markedBound_bounds (δ : ℝ) (r : ℕ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    (1 / 10 : ℝ) ^ (6 * r + 1) ≤ Formalism.G0.markedBound δ r (Formalism.MainNotions.G.goodU δ) ∧
      Formalism.G0.markedBound δ r (Formalism.MainNotions.G.goodU δ) ≤ 1 := by sorry
