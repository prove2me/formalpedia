-- Prove2me | Theorems.hex_f8.hex_af.Thm_GlobalTheory_TrueGeo_HtModel_bijective_comp
-- name    : GlobalTheory.TrueGeo.HtModel.bijective_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:56:57.671885+00:00
-- url     : https://prove2.me/theorems/f8af25c4-f2ca-5d8f-a929-85894a47cb06
-- title:
--   Ht Model: bijective comp
-- statement:
--   The Ht Model construction uses the bijective comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatValEqValAt.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatValEqValAt.lean#L28-L38

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_6a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSumStatement
import Definitions.hex_8b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEmbeddingsCardStatement
import Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraicStatement
import Definitions.hex_be.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointsEquivFibreStatement
import Definitions.hex_24.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtensionStatement
import Definitions.hex_28.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatValEqValAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtModel

theorem GlobalTheory.TrueGeo.HtModel.bijective_comp (F : Type) [Field F] [NumberField F] :
    Function.Bijective fun σ : F →+* ℂ => σ.comp (algebraMap (𝓞 F) F) := by sorry
