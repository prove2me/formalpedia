-- Prove2me | Theorems.hex_fa.hex_ac.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_refinedPoint_prime_smul
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.refinedPoint_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:08.56264+00:00
-- url     : https://prove2.me/theorems/faacba4c-ca41-5653-836d-3d15273d35eb
-- title:
--   Refined Chart Carrier Equivariant: refined Point prime smul
-- statement:
--   Prime relabelling commutes with every iterated refined chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L68-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L68-L79

import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open RefinedChartCarrierCore
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.refinedPoint_prime_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (s : Simplex p (p - 1)) (N : Nat) (rho : RefinementWord p N)
    (w : StandardSimplex (p - 1)) :
    (g • s).refinedPoint N rho w = g • s.refinedPoint N rho w := by sorry
