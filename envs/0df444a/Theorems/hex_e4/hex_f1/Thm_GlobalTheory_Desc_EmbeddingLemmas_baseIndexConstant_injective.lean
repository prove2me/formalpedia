-- Prove2me | Theorems.hex_e4.hex_f1.Thm_GlobalTheory_Desc_EmbeddingLemmas_baseIndexConstant_injective
-- name    : GlobalTheory.Desc.EmbeddingLemmas.baseIndexConstant_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:13.872701+00:00
-- url     : https://prove2.me/theorems/e4f129df-1c4f-5630-aa81-d37ad7964220
-- title:
--   Embedding Lemmas: base Index Constant injective
-- statement:
--   The Embedding Lemmas construction uses the base Index Constant injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyDescentSeparatedEmbedding.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyDescentSeparatedEmbedding.lean#L46-L48

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_7d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentGradedFamilyNonzeroStatement
import Definitions.hex_68.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierMultipleGlobalSectionsEqSpanRegularLatticStatement
import Definitions.hex_ab.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierMultipleGlobalSectionsChartEqSpanStatement
import Definitions.hex_8a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierSectionLocusOfAmpleSpanStatement
import Definitions.hex_f5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapIntegralSchemeToGradedProjModelStatement
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSeparatedProjModelGradedFunctionsStatement
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionToGradedModelFlatBaseChangeStatement
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_50.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDescentSeparatedEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.EmbeddingLemmas

theorem GlobalTheory.Desc.EmbeddingLemmas.baseIndexConstant_injective (σ : Setup) : Function.Injective σ.c₀ := by sorry
