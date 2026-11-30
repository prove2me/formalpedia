-- Prove2me | Theorems.hex_f1.hex_82.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_fst_congr
-- name    : LateralTheory.KummerTheory.AlgExtPf.eqv_fst_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:01.864133+00:00
-- url     : https://prove2.me/theorems/f182a5d6-ea47-5a5b-a1c6-5686f8738915
-- title:
--   Alg Ext Pf: eqv fst congr
-- statement:
--   The Alg Ext Pf construction uses the eqv fst congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AlgExtPf.lean#L35-L37

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AlgExtPf
variable {R : Type} [CommRing R] (F : Shv R)

theorem LateralTheory.KummerTheory.AlgExtPf.eqv_fst_congr {X Z W : Scheme.{0}} (f : X ⟶ Z) {h h' : W ⟶ Z} (e : h = h') :
    Eqv R (sch.map (pullback.fst f h)) F → Eqv R (sch.map (pullback.fst f h')) F := by sorry
