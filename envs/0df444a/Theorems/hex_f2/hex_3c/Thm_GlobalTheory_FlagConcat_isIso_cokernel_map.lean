-- Prove2me | Theorems.hex_f2.hex_3c.Thm_GlobalTheory_FlagConcat_isIso_cokernel_map
-- name    : GlobalTheory.FlagConcat.isIso_cokernel_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:49:29.549663+00:00
-- url     : https://prove2.me/theorems/f23ccaf7-5644-50f8-8b49-bcb450da90df
-- title:
--   Flag Concat: is Iso cokernel map
-- statement:
--   The Flag Concat construction uses the is Iso cokernel map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMetricFlagIsometry.lean#L197-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMetricFlagIsometry.lean#L197-L201

import Mathlib
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
import Definitions.hex_bf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricFlagIsometry
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
open CategoryTheory AlgebraicGeometry Limits Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.FlagChain
open GlobalTheory.VBExt (AdaptedChart)
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FlagConcat
variable {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] {W G Q' Q : 𝒞} {f : W ⟶ G} {α : W ⟶ Q'} {κ : G ⟶ Q} {ι : Q' ⟶ Q}

theorem GlobalTheory.FlagConcat.isIso_cokernel_map (sq : IsPullback f α κ ι) [Epi κ] : IsIso (cokernel.map f ι α κ sq.w) := by sorry
