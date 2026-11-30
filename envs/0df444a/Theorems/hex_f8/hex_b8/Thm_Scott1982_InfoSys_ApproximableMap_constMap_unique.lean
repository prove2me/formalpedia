-- Prove2me | Theorems.hex_f8.hex_b8.Thm_Scott1982_InfoSys_ApproximableMap_constMap_unique
-- name    : Scott1982.InfoSys.ApproximableMap.constMap_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:32.630039+00:00
-- url     : https://prove2.me/theorems/f8b8471f-95f0-5196-bf28-b80194f5bc34
-- title:
--   Approximable Map: const Map unique
-- statement:
--   Uniqueness: any map with constant value `b` equals `const b`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean#L67-L71
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean#L67-L71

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

theorem Scott1982.InfoSys.ApproximableMap.constMap_unique (b : B.Element) (f : ApproximableMap A B)
    (h : ∀ x : A.Element, f.toElement x = b) :
    f = constMap (A := A) b := by sorry
