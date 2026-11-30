-- Prove2me | Theorems.hex_e1.hex_e1.Thm_LateralTheory_KummerTheory_RedEpiPf_res_comp
-- name    : LateralTheory.KummerTheory.RedEpiPf.res_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:34:49.298133+00:00
-- url     : https://prove2.me/theorems/e1e15069-85f9-5e1e-a10e-3e01a076defd
-- title:
--   Red Epi Pf: res comp
-- statement:
--   The Red Epi Pf construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedEpiPf.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/RedEpiPf.lean#L9-L11

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_cd.hex_54.Def_Development_EtaleCohomology_KummerTheory_RedEpiPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.RedEpiPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.RedEpiPf.res_comp {R : Type} [CommRing R] {F : Shv R} {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U)
    (y : Sec F U) : Sec.res (k ≫ g) y = Sec.res k (Sec.res g y) := by sorry
