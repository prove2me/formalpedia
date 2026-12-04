-- Prove2me | Theorems.hex_f8.hex_d0.Thm_GlobalTheory_Proof_PlaceExtensionValues_rationalValues_iff
-- name    : GlobalTheory.Proof.PlaceExtensionValues.rationalValues_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:37.953952+00:00
-- url     : https://prove2.me/theorems/f8d09b51-0763-5eeb-a8f2-0158371165c9
-- title:
--   Place Extension Values: rational Values iff
-- statement:
--   The Place Extension Values construction uses the rational Values iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L292-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L292-L294

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Proof.PlaceExtensionValues.rationalValues_iff : RationalValues ↔ PlaceRow := by sorry
