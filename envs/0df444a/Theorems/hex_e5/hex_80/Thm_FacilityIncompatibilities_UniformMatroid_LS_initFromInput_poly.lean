-- Prove2me | Theorems.hex_e5.hex_80.Thm_FacilityIncompatibilities_UniformMatroid_LS_initFromInput_poly
-- name    : FacilityIncompatibilities.UniformMatroid.LS.initFromInput_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:47:16.462741+00:00
-- url     : https://prove2.me/theorems/e580e178-aaf2-49a1-910a-0f9e392b6b85
-- title:
--   The parser runs in polynomial time
-- statement:
--   The map from an input word to the initial macro state of the local search (parsing, integer scaling, initial parameters) is polynomial-time computable (Complexitylib, tidy polynomial time, with the state encoding `msEnc`).
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; polynomial running time

import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
set_option autoImplicit false

open Turing.MultiTapeTM

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem initFromInput_poly (a b Kc : ℕ) :
    ComputableTidilyInPolyTime (initFromInput a b Kc) encBits msEnc := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
