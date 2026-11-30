-- Prove2me | Theorems.hex_ff.hex_fa.Thm_LateralTheory_KummerTheory_TwExtPf_TwExt_of
-- name    : LateralTheory.KummerTheory.TwExtPf.TwExt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:26.149836+00:00
-- url     : https://prove2.me/theorems/fffaa710-660a-5d82-a611-f547d3437760
-- title:
--   Tw Ext Pf: Tw Ext of
-- statement:
--   The Tw Ext Pf construction uses the Tw Ext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwExtPf.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwExtPf.lean#L13-L29

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_90.hex_09.Def_Development_EtaleCohomology_KummerTheory_TwExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwExtPf

theorem LateralTheory.KummerTheory.TwExtPf.TwExt_of (hT : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyGenerated) (hM : LateralTheory.EtaleFoundations.EtaleSheafMonoEpiSectionCriteria) :
    LateralTheory.KummerTheory.BockCut.TwExt := by sorry
