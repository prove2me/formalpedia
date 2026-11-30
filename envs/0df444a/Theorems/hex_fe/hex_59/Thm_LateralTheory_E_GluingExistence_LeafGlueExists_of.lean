-- Prove2me | Theorems.hex_fe.hex_59.Thm_LateralTheory_E_GluingExistence_LeafGlueExists_of
-- name    : LateralTheory.E.GluingExistence.LeafGlueExists_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:44.817911+00:00
-- url     : https://prove2.me/theorems/fe59e4b0-ac82-594c-bb5f-5aa1c4199ae3
-- title:
--   Gluing Existence: Leaf Glue Exists of
-- statement:
--   The Gluing Existence construction uses the Leaf Glue Exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluingExistence.lean#L47-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluingExistence.lean#L47-L108

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_46.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_GluingExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.GluingExistence

theorem LateralTheory.E.GluingExistence.LeafGlueExists_of : LeafGlueExists := by sorry
