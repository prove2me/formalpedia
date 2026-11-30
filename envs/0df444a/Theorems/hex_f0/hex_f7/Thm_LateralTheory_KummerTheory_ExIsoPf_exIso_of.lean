-- Prove2me | Theorems.hex_f0.hex_f7.Thm_LateralTheory_KummerTheory_ExIsoPf_exIso_of
-- name    : LateralTheory.KummerTheory.ExIsoPf.exIso_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:14.825764+00:00
-- url     : https://prove2.me/theorems/f0f78935-e2d3-5fcc-9ff5-0162a82105bd
-- title:
--   Ex Iso Pf: ex Iso of
-- statement:
--   The Ex Iso Pf construction uses the ex Iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L106-L108

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_a4.hex_29.Def_Development_EtaleCohomology_KummerTheory_ExIsoPf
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
open LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExIsoPf
variable {Λ : Type} [CommRing Λ]

theorem LateralTheory.KummerTheory.ExIsoPf.exIso_of (hD : Dict) (hL : LhSec) : ExIso := by sorry
