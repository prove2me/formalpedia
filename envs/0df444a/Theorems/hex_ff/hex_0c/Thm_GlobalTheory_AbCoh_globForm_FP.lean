-- Prove2me | Theorems.hex_ff.hex_0c.Thm_GlobalTheory_AbCoh_globForm_FP
-- name    : GlobalTheory.AbCoh.globForm_FP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:45:12.68575+00:00
-- url     : https://prove2.me/theorems/ff0c81fb-04dd-5dd1-a379-89efd0935ef6
-- title:
--   Ab Coh: glob Form FP
-- statement:
--   The Ab Coh construction uses the glob Form FP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeGlobalOneFormsProjectiveRank.lean#L60-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeGlobalOneFormsProjectiveRank.lean#L60-L97

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeOneFormFrameAndSquareStatement
import Definitions.hex_6b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseChangeCompatibleGlobalOneFormsStatement
import Definitions.hex_1a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleGlobalOneFormsFiniteProjectiveStatement
import Definitions.hex_c8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeGlobalOneFormsProjectiveRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.globForm_FP : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → FP R (GlobForm A.hom) g := by sorry
