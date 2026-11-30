-- Prove2me | Theorems.hex_eb.hex_10.Thm_GlobalTheory_ThA_TorusElt_aT_mem
-- name    : GlobalTheory.ThA.TorusElt.aT_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:22:21.536129+00:00
-- url     : https://prove2.me/theorems/eb104af2-9789-4bd5-afa5-eeac830f6fe6
-- title:
--   Torus Elt: a T mem
-- statement:
--   The Torus Elt construction uses the a T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L74-L80

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}

theorem GlobalTheory.ThA.TorusElt.aT_mem (hα : α ≠ 0) : aT k r α ∈ B.GV k r := by sorry
