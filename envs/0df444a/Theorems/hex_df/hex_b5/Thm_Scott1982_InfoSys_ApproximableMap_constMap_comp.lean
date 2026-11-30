-- Prove2me | Theorems.hex_df.hex_b5.Thm_Scott1982_InfoSys_ApproximableMap_constMap_comp
-- name    : Scott1982.InfoSys.ApproximableMap.constMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:44.336962+00:00
-- url     : https://prove2.me/theorems/dfb5c1de-31ff-5ef1-975b-77595e16addb
-- title:
--   Approximable Map: const Map comp
-- statement:
--   **Proposition 5.6(iii).** `(const b) ∘ g = const b`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean#L80-L83
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean#L80-L83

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

theorem Scott1982.InfoSys.ApproximableMap.constMap_comp (b : B.Element) (g : ApproximableMap D A) :
    comp (constMap (A := A) b) g = constMap (A := D) b := by sorry
