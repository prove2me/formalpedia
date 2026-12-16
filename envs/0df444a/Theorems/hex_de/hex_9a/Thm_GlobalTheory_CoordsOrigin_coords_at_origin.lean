-- Prove2me | Theorems.hex_de.hex_9a.Thm_GlobalTheory_CoordsOrigin_coords_at_origin
-- name    : GlobalTheory.CoordsOrigin.coords_at_origin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:26.400602+00:00
-- url     : https://prove2.me/theorems/de9a6012-12cf-5213-88b1-8f2b64e0e4df
-- title:
--   Coords Origin: coords at origin
-- statement:
--   The Coords Origin construction uses the coords at origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCommGroupLocalCoordinatesAtOrigin.lean#L26-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCommGroupLocalCoordinatesAtOrigin.lean#L26-L74

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_fe.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingDualNumber
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeStalkEvalAtOriginOriginStalkConstants
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldApplyConstantEqZero
import Definitions.hex_f7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermOriginConstantSectionEqOriginStalkConstants
import Definitions.hex_54.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldEvalOriginEqTangentDerivativStatement
import Definitions.hex_f6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivativeAtOriginAddTangentVectorStatement
import Definitions.hex_2a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivativeAtOriginSmulTangentVectorStatement
import Definitions.hex_cf.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorEqOfTangentDerivativeAtOriginEqStatement
import Definitions.hex_8a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorOfOriginDerivationStatement
import Definitions.hex_f4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginLocalRingNoetherianFreeUnitSectionConormalStatement
import Definitions.hex_f8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationFamilyCotangentBasisStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCommGroupLocalCoordinatesAtOrigin
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_72.Thm_GlobalTheory_ThetaFn_IsPullConst_origin
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CoordsOrigin
open GlobalTheory GlobalTheory.CoordsOrigin

theorem GlobalTheory.CoordsOrigin.coords_at_origin : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], Smooth G.hom → ∀ (n : ℕ) (v : Module.Basis (Fin n) R (TanM (𝟙 (Sp R)) G)) (dd : Fin n → Fld G.left), (∀ a, IsInv G (v a) (dd a)) → ∀ δ : Fin n → Derivation ℤ (G.left.presheaf.stalk (origin G)) (G.left.presheaf.stalk (origin G)), (∀ a O (hO : origin G ∈ O) f, δ a ((G.left.presheaf.germ O (origin G) hO).hom f) = (G.left.presheaf.germ O (origin G) hO).hom (dd a O f)) → ∃ z : Fin n → G.left.presheaf.stalk (origin G), (∀ i, evO G (z i) = 0) ∧ (∀ a i, evO G (δ a (z i)) = if a = i then 1 else 0) ∧ maximalIdeal (G.left.presheaf.stalk (origin G)) = (maximalIdeal R).map (constO G) ⊔ Ideal.span (Set.range z) := by sorry
