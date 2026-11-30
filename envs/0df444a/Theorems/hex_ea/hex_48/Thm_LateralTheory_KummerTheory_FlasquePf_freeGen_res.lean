-- Prove2me | Theorems.hex_ea.hex_48.Thm_LateralTheory_KummerTheory_FlasquePf_freeGen_res
-- name    : LateralTheory.KummerTheory.FlasquePf.freeGen_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:26:13.949026+00:00
-- url     : https://prove2.me/theorems/ea4850b9-816d-5a81-b9e8-dc1b557ffd48
-- title:
--   Flasque Pf: free Gen res
-- statement:
--   The Flasque Pf construction uses the free Gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FlasquePf.lean#L26-L35

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FlasquePf
variable {R : Type} [CommRing R]

theorem LateralTheory.KummerTheory.FlasquePf.freeGen_res (P : PSh) {V U : Scheme.{0}} (h : V ⟶ U) (x : P.obj (op U)) :
    Sec.res h (freeGen R P U x) = freeGen R P V (P.map h.op x) := by sorry
