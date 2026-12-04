-- Prove2me | Theorems.hex_f5.hex_7a.Thm_PI_VolStabSW_DeterminantAdmissible_generateFrom_boxes
-- name    : PI.VolStabSW.DeterminantAdmissible.generateFrom_boxes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:07:51.77059+00:00
-- url     : https://prove2.me/theorems/f57a1ea6-bc85-5164-92ad-1ef5f037d6c8
-- title:
--   Determinant Admissible: generate From boxes
-- statement:
--   The Determinant Admissible construction uses the generate From boxes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DetAdmB.lean#L201-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DetAdmB.lean#L201-L225

import Mathlib
import Definitions.hex_85.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmA
import Definitions.hex_01.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]

theorem PI.VolStabSW.DeterminantAdmissible.generateFrom_boxes : generateFrom (boxes F ι) = (MeasurableSpace.pi : MeasurableSpace (ι → Af F)) := by sorry
