-- Prove2me | Theorems.hex_e1.hex_5c.Thm_LateralTheory_KummerTheory_LHCut_locCone_of
-- name    : LateralTheory.KummerTheory.LHCut.locCone_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:39.430956+00:00
-- url     : https://prove2.me/theorems/e15cadca-f145-406a-95c3-5f09f775caf7
-- title:
--   LHCut: loc Cone of
-- statement:
--   The LHCut construction uses the loc Cone of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleLerayHirschConeSourceComponentVanishesAfter.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleLerayHirschConeSourceComponentVanishesAfter.lean#L184-L186

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_5f.hex_88.Def_Development_EtaleCohomology_KummerTheory_EtaleLerayHirschConeSourceComponentVanishesAfter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.locCone_of (hD : Dict) (hL : LhSec) (hA : ConeAlg) : LocCone := by sorry
