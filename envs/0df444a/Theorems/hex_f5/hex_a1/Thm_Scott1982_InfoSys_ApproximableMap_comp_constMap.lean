-- Prove2me | Theorems.hex_f5.hex_a1.Thm_Scott1982_InfoSys_ApproximableMap_comp_constMap
-- name    : Scott1982.InfoSys.ApproximableMap.comp_constMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:32.891664+00:00
-- url     : https://prove2.me/theorems/f5a1f55f-dc2b-5217-a6be-ce6851723d45
-- title:
--   Approximable Map: comp const Map
-- statement:
--   **Proposition 5.6(ii).** `f ∘ (const b) = const (f(b))`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean#L74-L77
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean#L74-L77

import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
variable {A : InfoSys α} {B : InfoSys β} {C : InfoSys γ} {D : InfoSys δ}

theorem Scott1982.InfoSys.ApproximableMap.comp_constMap (f : ApproximableMap B C) (b : B.Element) :
    comp f (constMap (A := A) b) = constMap (A := A) (f.toElement b) := by sorry
