-- Prove2me | Theorems.hex_e5.hex_8b.Thm_GlobalTheory_ThA_TorusElt_norm_pow_eq
-- name    : GlobalTheory.ThA.TorusElt.norm_pow_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:07:49.195468+00:00
-- url     : https://prove2.me/theorems/e58b54a7-918c-423d-a254-c4eac4f2cf2c
-- title:
--   Torus Elt: norm pow eq
-- statement:
--   The Torus Elt construction uses the norm pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L198-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTorusElementProperties.lean#L198-L200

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

theorem GlobalTheory.ThA.TorusElt.norm_pow_eq (α : ℂ) (m : ℕ) : ((‖α‖ ^ (2 * m) : ℝ) : ℂ) = (star α) ^ m * α ^ m := by sorry
