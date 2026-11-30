-- Prove2me | Theorems.hex_e5.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_mem_ball_avoiding_all_of_vectorBlockCertificates
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_mem_ball_avoiding_all_of_vectorBlockCertificates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:48.772275+00:00
-- url     : https://prove2.me/theorems/e581398c-0e7a-5e30-9a5b-79fde7f040b5
-- title:
--   Route B: exists mem ball avoiding all of vector Block Certificates
-- statement:
--   Simultaneous perturbation follows once every finite mixed-face case is
--   supplied with its vector-block coordinate certificate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean#L125-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBVectorFiberElimination.lean#L125-L140

import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_ba.hex_64.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBVectorFiberElimination
set_option autoImplicit true
open NRR
open MeasureTheory
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
open EquivariantPrismGenericPerturbation
attribute [instance]
  VectorBlockEliminationData.instMeasureSpaceRest
  VectorBlockEliminationData.instSFiniteVolumeRest

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_mem_ball_avoiding_all_of_vectorBlockCertificates
    {p N₀ N₁ M L : Nat}
    (hp : Nat.Prime p)
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (base : Assignment hp C)
    (center : MovableParameterSpace hp C)
    (radius : Real)
    (hball : volume (Metric.ball center radius) ≠ 0)
    (hcert : ∀ κ : MixedFaceCase hp C,
      MixedFaceVectorBlockCertificate hp C base κ) :
    ∃ x ∈ Metric.ball center radius,
      ∀ κ : MixedFaceCase hp C, x ∉ mixedFaceBadSet hp C base κ := by sorry
