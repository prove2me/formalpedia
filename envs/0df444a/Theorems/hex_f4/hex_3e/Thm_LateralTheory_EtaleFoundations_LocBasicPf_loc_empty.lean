-- Prove2me | Theorems.hex_f4.hex_3e.Thm_LateralTheory_EtaleFoundations_LocBasicPf_loc_empty
-- name    : LateralTheory.EtaleFoundations.LocBasicPf.loc_empty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:21:07.088754+00:00
-- url     : https://prove2.me/theorems/f43eecdd-123e-5611-a1e6-ef41d8b7b3fa
-- title:
--   Loc Basic Pf: loc empty
-- statement:
--   The Loc Basic Pf construction uses the loc empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocalPropertyBasicClosureProperties.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocalPropertyBasicClosureProperties.lean#L64-L65

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.LocBasicPf

theorem LateralTheory.EtaleFoundations.LocBasicPf.loc_empty (U : Scheme.{0}) [IsEmpty U] (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop) : Loc U P := by sorry
