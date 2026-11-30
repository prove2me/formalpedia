-- Prove2me | Theorems.hex_f2.hex_93.Thm_Scott1982_InfoSys_ApproximableMap_proposition_7_4_unique
-- name    : Scott1982.InfoSys.ApproximableMap.proposition_7_4_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:37.580392+00:00
-- url     : https://prove2.me/theorems/f2936a2a-fc91-466a-ab00-b00957431963
-- title:
--   Approximable Map: proposition 7 4 unique
-- statement:
--   **Proposition 7.4.** Uniqueness via the Theorem 7.3 least-fixed-point property
--   (Plotkin’s (ii) is the fixed-point equation; leastness is 7.3(iii)).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L157-L161
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition74.lean#L157-L161

import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_39.hex_0d.Def_Scott1982_Proposition74
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.ApproximableMap.proposition_7_4_unique (f : ApproximableMap A A) (φ : A.Element)
    (hii : f.toElement φ = φ)
    (hleast : ∀ x : A.Element, f.toElement x ≤ x → φ ≤ x) :
    φ = fixElement A f := by sorry
