-- Prove2me | Theorems.hex_ff.hex_b9.Thm_GlobalTheory_PicZeroVan_prod_res_pullU_one
-- name    : GlobalTheory.PicZeroVan.prod_res_pullU_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:53:56.621148+00:00
-- url     : https://prove2.me/theorems/ffb99b94-d070-5c70-a47c-3af4addaf69c
-- title:
--   Pic Zero Van: prod res pull U one
-- statement:
--   The Pic Zero Van construction uses the prod res pull U one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechComplexAcyclicAdditiveLineBundleNoSections.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechComplexAcyclicAdditiveLineBundleNoSections.lean#L57-L60

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyZeroEquivSections
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_68.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProdStatement
import Definitions.hex_fb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechComplexAcyclicAdditiveLineBundleNoSections
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PicZeroVan

theorem GlobalTheory.PicZeroVan.prod_res_pullU_one {X X' : Scheme.{0}} {J : Type} [Fintype J] (φ : J → (X' ⟶ X))
    (ε : J → ℤ) (W : X'.Opens) (V : J → X.Opens) (h : ∀ k, W ≤ φ k ⁻¹ᵁ V k) :
    ∏ k, res (h k) (pullU (φ k) (V k) 1) ^ ε k = 1 := by sorry
