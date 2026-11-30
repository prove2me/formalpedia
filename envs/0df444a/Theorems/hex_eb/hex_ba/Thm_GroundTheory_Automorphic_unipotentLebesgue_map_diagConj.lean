-- Prove2me | Theorems.hex_eb.hex_ba.Thm_GroundTheory_Automorphic_unipotentLebesgue_map_diagConj
-- name    : GroundTheory.Automorphic.unipotentLebesgue_map_diagConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:38.75176+00:00
-- url     : https://prove2.me/theorems/ebba066d-c531-507f-92ac-b3534ac83df1
-- title:
--   Automorphic: unipotent Lebesgue map diag Conj
-- statement:
--   The Automorphic construction uses the unipotent Lebesgue map diag Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L269-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean#L269-L289

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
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
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]

theorem GroundTheory.Automorphic.unipotentLebesgue_map_diagConj (a : diagPosSubgroup n 𝕜) :
    Measure.map (diagConj a) (unipotentLebesgue (𝕜 := 𝕜) (n := n)) =
      ((iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞))⁻¹ • unipotentLebesgue := by sorry
