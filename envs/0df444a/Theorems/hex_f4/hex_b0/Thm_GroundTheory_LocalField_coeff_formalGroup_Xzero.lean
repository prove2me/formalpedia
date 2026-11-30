-- Prove2me | Theorems.hex_f4.hex_b0.Thm_GroundTheory_LocalField_coeff_formalGroup_Xzero
-- name    : GroundTheory.LocalField.coeff_formalGroup_Xzero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:35.692244+00:00
-- url     : https://prove2.me/theorems/f4b0b0d1-87f5-46f9-b90d-6a3290f7f6c8
-- title:
--   Local Field: coeff formal Group Xzero
-- statement:
--   The Local Field construction uses the coeff formal Group Xzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorFormalGroup.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorFormalGroup.lean#L14-L24

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {R : Type*} [CommRing R] (F : FormalGroup R)

theorem GroundTheory.LocalField.coeff_formalGroup_Xzero (j : ℕ) :
    PowerSeries.coeff j F.Xzero = coeff (Finsupp.single 0 j) F.toPowerSeries := by sorry
