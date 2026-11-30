-- Prove2me | Theorems.hex_f3.hex_59.Thm_LateralTheory_KummerTheory_DE_phi_gen
-- name    : LateralTheory.KummerTheory.DE.phi_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:22.845898+00:00
-- url     : https://prove2.me/theorems/f3593458-b438-5518-99fb-751e7b37ca84
-- title:
--   DE: phi gen
-- statement:
--   The DE construction uses the phi gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictExistPf.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DictExistPf.lean#L29-L34

import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_2a.hex_93.Def_Development_EtaleCohomology_KummerTheory_DictExistPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DE
variable {R : Type} [CommRing R] {I : Cx R} {X : Scheme.{0}} {n : ℤ}

theorem LateralTheory.KummerTheory.DE.phi_gen (a : Sec (I.X n) X) (U : Scheme.{0}) (x : U ⟶ X) :
    Sec.map (phi a) (freeGen R (yoneda.obj X) U x) = Sec.res x a := by sorry
