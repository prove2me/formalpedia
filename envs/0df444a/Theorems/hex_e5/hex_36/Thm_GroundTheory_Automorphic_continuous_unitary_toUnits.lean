-- Prove2me | Theorems.hex_e5.hex_36.Thm_GroundTheory_Automorphic_continuous_unitary_toUnits
-- name    : GroundTheory.Automorphic.continuous_unitary_toUnits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:57.111952+00:00
-- url     : https://prove2.me/theorems/e53695af-b96d-55c1-b2b2-005229ab97be
-- title:
--   Automorphic: continuous unitary to Units
-- statement:
--   The Automorphic construction uses the continuous unitary to Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L334-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L334-L336

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

theorem GroundTheory.Automorphic.continuous_unitary_toUnits :
    Continuous (fun k : unitaryGroup n 𝕜 => Unitary.toUnits k) := by sorry
