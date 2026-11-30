-- Prove2me | Theorems.hex_dd.hex_46.Thm_FacilityIncompatibilities_UniformMatroid_LS_macroStep_poly
-- name    : FacilityIncompatibilities.UniformMatroid.LS.macroStep_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:29:58.778063+00:00
-- url     : https://prove2.me/theorems/dd46d6b6-8aec-57b4-b34d-f6c29240cab4
-- title:
--   One macro step runs in polynomial time
-- statement:
--   One macro step of the local search (Bellman–Ford, price update, path reconstruction, augmentation and the local-search bookkeeping), as a function of the oracle answers and the encoded macro state, is polynomial-time computable on all inputs.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; polynomial running time

import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
set_option autoImplicit false

open Turing.MultiTapeTM

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem macroStep_poly (a b : ℕ) :
    ComputableTidilyInPolyTime (fun p : List Bool × MS => macroStep a b p.1 p.2)
      (encPair (encList encBool) msEnc) msEnc := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
