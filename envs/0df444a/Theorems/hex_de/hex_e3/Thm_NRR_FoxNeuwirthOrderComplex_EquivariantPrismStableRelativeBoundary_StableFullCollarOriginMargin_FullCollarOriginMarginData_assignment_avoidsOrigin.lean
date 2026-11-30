-- Prove2me | Theorems.hex_de.hex_e3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableFullCollarOriginMargin_FullCollarOriginMarginData_assignment_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData.assignment_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:35:40.584419+00:00
-- url     : https://prove2.me/theorems/dee34067-3bf9-5a57-8170-6e353f63db56
-- title:
--   Full Collar Origin Margin Data: assignment avoids Origin
-- statement:
--   The stored assignment is origin-free, now as an immediate consequence of its quantitative
--   margin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMargin.lean#L102-L112
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMargin.lean#L102-L112

import Definitions.hex_9c.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_StablePatchedHomotopyFineMargin
import Definitions.hex_2a.hex_7a.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMargin
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open StablePatchedHomotopyFineMargin
open EquivariantPrismGenericPerturbation
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableFullCollarOriginMargin.FullCollarOriginMarginData.assignment_avoidsOrigin
    {hp : Nat.Prime p}
    {F₀ F₁ : ZeroFreeMap hp}
    {H : ZeroFreeHomotopy hp F₀ F₁}
    {A₀ : StableRegularApproximation hp F₀.map}
    {A₁ : StableRegularApproximation hp F₁.map}
    (D : FullCollarOriginMarginData hp H A₀ A₁)
    (q : D.collar.cells.Cell) :
    AvoidsOrigin (localVertexMap hp D.collar.cells D.assignment q) := by sorry
