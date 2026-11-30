-- Prove2me | Theorems.hex_ee.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_LieSections_exists_affine_chart
-- name    : GlobalTheory.CompanionTheory.Ar.LieSections.exists_affine_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:39:19.156816+00:00
-- url     : https://prove2.me/theorems/eec4ac39-4cff-5f20-b6f7-a9c6fbe63681
-- title:
--   Lie Sections: exists affine chart
-- statement:
--   The Lie Sections construction uses the exists affine chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalLieModelExtends.lean#L40-L57

import Mathlib
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_ce.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSections
open GlobalTheory.CompanionTheory.Ar.LieTangent GlobalTheory.CompanionTheory.Ar.LieVB
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]
variable [Smooth G.hom] [IsCommMonObj G]

theorem GlobalTheory.CompanionTheory.Ar.LieSections.exists_affine_chart (G : Over X) [GrpObj G] [Smooth G.hom] [IsCommMonObj G] (y : X) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (F : Type) (_ : AddCommGroup F) (_ : Module Γ(X, U) F)
      (_ : LieModel G (R := Γ(X, U)) hU.fromSpec F) (n : ℕ) (_ : Module.Basis (Fin n) Γ(X, U) F), y ∈ U := by sorry
