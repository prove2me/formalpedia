-- Prove2me | Theorems.hex_e1.hex_f0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_stableHomotopyInvariance_of_collarExistence
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.stableHomotopyInvariance_of_collarExistence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:49.560155+00:00
-- url     : https://prove2.me/theorems/e1f0ef78-878a-5d23-a5ab-01e857e14c50
-- title:
--   Equivariant Prism Stable Relative Boundary: stable Homotopy Invariance of collar Existence
-- statement:
--   Existence of stable collars implies the stable homotopy-invariance theorem.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarComparison.lean#L111-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarComparison.lean#L111-L115

import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_fb.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarComparison
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismGenericPerturbation
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.stableHomotopyInvariance_of_collarExistence
    (HC : StableCollarExistenceTheorem) :
    StableHomotopyInvarianceTheorem := by sorry
