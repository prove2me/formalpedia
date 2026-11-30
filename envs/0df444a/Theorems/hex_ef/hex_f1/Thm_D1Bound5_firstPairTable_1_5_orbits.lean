-- Prove2me | Theorems.hex_ef.hex_f1.Thm_D1Bound5_firstPairTable_1_5_orbits
-- name    : D1Bound5.firstPairTable_1_5_orbits
-- status  : Proved
-- author  : @tp
-- created : 2026-10-23T23:40:12.442192+00:00
-- url     : https://prove2.me/theorems/eff1bd93-05e5-47c8-955a-f93a6805eccc
-- title:
--   First Pair Table 1 5 orbits
-- statement:
--   Auxiliary result `firstPairTable_1_5_orbits` in the proof of the bound five for Diophantine D(1) sets in imaginary quadratic integer rings. The formal statement specifies its hypotheses and conclusion; a mathematical prose description remains to be supplied.
-- source:
--   D1Bound5/FirstPairData.lean, lines 140-142, SHA-256 7313a343cb5732f1d2357b582d7fff94832a88101669f0b066de7d6ee8e698a5. Project: https://github.com/tomislav-math/d1-bound5-lean

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000







































































theorem _root_.D1Bound5.firstPairTable_1_5_orbits :
    firstPairs_1_5.toFinset = firstPairRepresentatives_1_5.biUnion (firstPairOrbit 1) := by sorry







































































end D1Bound5
end
