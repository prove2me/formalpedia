-- Prove2me | Theorems.hex_dd.hex_3b.Thm_GlobalTheory_T_exists_finite_normal_model_of_residue_finite
-- name    : GlobalTheory.T.exists_finite_normal_model_of_residue_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:00:25.558486+00:00
-- url     : https://prove2.me/theorems/dd3bf9c1-b81a-5243-8a6a-60762b983f5d
-- title:
--   T: exists finite normal model of residue finite
-- statement:
--   The T construction uses the exists finite normal model of residue finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFiniteNormalModelOfResidueFiniteStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFiniteNormalModelOfResidueFiniteStatement.lean#L12-L13

import Mathlib
import Definitions.hex_ea.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteNormalModelOfResidueFinite
import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e2.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteNormalModelOfResidueFiniteStatement
import Theorems.hex_d0.hex_ff.Thm_GlobalTheory_CompanionTheory_Relay_exists_finite_normal_model_of_residue_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_normal_model_of_residue_finite : ∀ (X : Scheme.{0}) (s : X ⟶ Sp ℤ), IsProjOver s → ∀ (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Sp Ω ⟶ X), (Scheme.descResidueField (Scheme.stalkClosedPointTo ξ)).hom.Finite → ∃ (n : ℕ) (x : Fin n → Ω) (M : PModel ℤ x) (π : M.X ⟶ X), Flat.NormalCpt M.ξ ∧ IsFinite π ∧ M.ξ ≫ π = ξ := by sorry
