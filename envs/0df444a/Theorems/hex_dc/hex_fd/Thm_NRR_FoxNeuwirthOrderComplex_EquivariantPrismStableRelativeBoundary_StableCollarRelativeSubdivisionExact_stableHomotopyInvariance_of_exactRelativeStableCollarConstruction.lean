-- Prove2me | Theorems.hex_dc.hex_fd.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableCollarRelativeSubdivisionExact_stableHomotopyInvariance_of_exactRelativeStableCollarConstruction
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.stableHomotopyInvariance_of_exactRelativeStableCollarConstruction
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-30T13:28:54.804553+00:00
-- url     : https://prove2.me/theorems/dcfd3010-06e5-539a-8528-190a484f088d
-- title:
--   Stable Collar Relative Subdivision Exact: stable Homotopy Invariance of exact Relative Stable Collar Construction
-- statement:
--   The exact construction theorem implies the project stable-homotopy-invariance interface.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L163-L167
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableCollarRelativeSubdivisionExact.lean#L163-L167

import Definitions.hex_c9.hex_fc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivision
import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableCollarRelativeSubdivisionExact.stableHomotopyInvariance_of_exactRelativeStableCollarConstruction
    (HC : ExactRelativeStableCollarConstructionTheorem) :
    StableHomotopyInvarianceTheorem := by sorry
