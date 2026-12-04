-- Prove2me | Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
-- name    : P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:09:58.173474+00:00
-- url     : https://prove2.me/theorems/e5136a6c-fd0b-5ca6-9e70-c2fe2f29da2f
-- title:
--   P2 M Formalism Per6 Loc2 lift mk  727f58f5637a: P2 M Formalism Per6 Loc2 lift mk  727f58f5637a
-- statement:
--   The P2 M Formalism Per6 Loc2 lift mk  727f58f5637a construction uses the P2 M Formalism Per6 Loc2 lift mk  727f58f5637a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InstCommRingBcris.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InstCommRingBcris.lean#L42-L46

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.Per6
open GroundTheory.PAdicHodge
variable {A : Type} [CommRing A] (a t : A)
variable {a t}

theorem P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a {E : Type} [CommRing E] (f : A →+* E) (ha : IsUnit (f a)) (ht : IsUnit (f t))
    (x : A) : Loc2.lift f ha ht (Loc2.mk₀ a t x) = f x := by sorry

alias «Formalism».«Per6».«Loc2».«lift_mk₀» := P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a
