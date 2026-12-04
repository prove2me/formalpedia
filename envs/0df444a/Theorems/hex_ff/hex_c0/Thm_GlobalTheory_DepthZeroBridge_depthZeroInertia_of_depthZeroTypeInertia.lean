-- Prove2me | Theorems.hex_ff.hex_c0.Thm_GlobalTheory_DepthZeroBridge_depthZeroInertia_of_depthZeroTypeInertia
-- name    : GlobalTheory.DepthZeroBridge.depthZeroInertia_of_depthZeroTypeInertia
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:59:37.537294+00:00
-- url     : https://prove2.me/theorems/ffc0c210-2588-5987-a795-09f559e91190
-- title:
--   Depth Zero Bridge: depth Zero Inertia of depth Zero Type Inertia
-- statement:
--   The Depth Zero Bridge construction uses the depth Zero Inertia of depth Zero Type Inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroInertiaOfLanglands.lean#L36-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DepthZeroInertiaOfLanglands.lean#L36-L120

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlaceStatement
import Definitions.hex_c3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerCharacterFactorsAbsoluteGaloisAbelianizatiStatement
import Definitions.hex_61.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinInertiaIsUnitAtStatement
import Definitions.hex_1f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerApproxUnitAdicCompletionStatement
import Definitions.hex_b1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueFieldEmbeddingPlaceOverStatement
import Definitions.hex_e7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRegularCharacterLabelRootProductStatement
import Definitions.hex_e1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
open GlobalTheory GlobalTheory.DepthZeroBridge
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped Pointwise

theorem GlobalTheory.DepthZeroBridge.depthZeroInertia_of_depthZeroTypeInertia : GlobalTheory.Published.DepthZeroTypeInertia → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.LocalLanglandsGL →
    GlobalTheory.Published.DepthZeroInertia := by sorry
