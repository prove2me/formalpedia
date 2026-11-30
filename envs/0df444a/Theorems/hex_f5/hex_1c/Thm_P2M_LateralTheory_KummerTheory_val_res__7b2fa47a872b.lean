-- Prove2me | Theorems.hex_f5.hex_1c.Thm_P2M_LateralTheory_KummerTheory_val_res__7b2fa47a872b
-- name    : P2M_LateralTheory_KummerTheory_val_res__7b2fa47a872b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:10.587691+00:00
-- url     : https://prove2.me/theorems/f51c6ea2-3fa0-5d78-a3ff-095a77d18ea8
-- title:
--   P2 M Lateral Theory Kummer Theory val res  7b2fa47a872b: P2 M Lateral Theory Kummer Theory val res  7b2fa47a872b
-- statement:
--   The P2 M Lateral Theory Kummer Theory val res  7b2fa47a872b construction uses the P2 M Lateral Theory Kummer Theory val res  7b2fa47a872b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictPfEv.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictPfEv.lean#L21-L34

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_e7.hex_47.Def_Development_EtaleCohomology_KummerTheory_DictPfEv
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
open LateralTheory LateralTheory.KummerTheory

theorem P2M_LateralTheory_KummerTheory_val_res__7b2fa47a872b (R : Type) [CommRing R] {P : PSh} {F : Shv R} (φ : (free R).obj P ⟶ F) (V U : Scheme.{0}) (g : V ⟶ U)
    (x : P.obj (op U)) :
    Sec.res g ((φ.hom.app (op U)).hom (freeGen R P U x)) = (φ.hom.app (op V)).hom (freeGen R P V (P.map g.op x)) := by sorry

alias «LateralTheory».«KummerTheory».«val_res'» := P2M_LateralTheory_KummerTheory_val_res__7b2fa47a872b
