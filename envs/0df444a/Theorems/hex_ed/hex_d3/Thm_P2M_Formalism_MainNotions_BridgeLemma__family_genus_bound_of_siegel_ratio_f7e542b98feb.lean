-- Prove2me | Theorems.hex_ed.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__family_genus_bound_of_siegel_ratio_f7e542b98feb
-- name    : P2M_Formalism_MainNotions_BridgeLemma__family_genus_bound_of_siegel_ratio_f7e542b98feb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:01.062189+00:00
-- url     : https://prove2.me/theorems/edd3ab7d-7458-5911-b6d9-8aa21fd3aa6c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  family genus bound of siegel ratio f7e542b98feb: P2 M Formalism Main Notions Bridge Lemma  family genus bound of siegel ratio f7e542b98feb
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  family genus bound of siegel ratio f7e542b98feb construction uses the P2 M Formalism Main Notions Bridge Lemma  family genus bound of siegel ratio f7e542b98feb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyGenusBoundOfSiegelRatio.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyGenusBoundOfSiegelRatio.lean#L72-L74

import Definitions.hex_9e.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_TraceInnerPosOfOrthonormalPair
import Definitions.hex_ef.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsSmallMemFractionalIdeal
import Definitions.hex_8f.hex_8c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_8b.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PlaneMassBoundOfFacts
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps)

theorem P2M_Formalism_MainNotions_BridgeLemma__family_genus_bound_of_siegel_ratio_f7e542b98feb (Cg cb Cu cT CT C0 A : ℝ) (hS : Formalism.HermitianLatticesTheory.SiegelMassRatio) (hCl : 1 ≤ sCl Fm) :
    VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 A := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«family_genus_bound_of_siegel_ratio» := P2M_Formalism_MainNotions_BridgeLemma__family_genus_bound_of_siegel_ratio_f7e542b98feb
