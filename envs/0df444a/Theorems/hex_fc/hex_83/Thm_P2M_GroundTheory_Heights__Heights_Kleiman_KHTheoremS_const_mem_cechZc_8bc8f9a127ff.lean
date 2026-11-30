-- Prove2me | Theorems.hex_fc.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_const_mem_cechZc_8bc8f9a127ff
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_const_mem_cechZc_8bc8f9a127ff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:07.853119+00:00
-- url     : https://prove2.me/theorems/fc8386dd-eca4-57cc-b360-8988dce3e2e2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S const mem cech Zc 8bc8f9a127ff: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S const mem cech Zc 8bc8f9a127ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S const mem cech Zc 8bc8f9a127ff construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S const mem cech Zc 8bc8f9a127ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L138-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L138-L150

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_const_mem_cechZc_8bc8f9a127ff {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
    [IsScalarTower S (MRingOver S ι) M] {𝓜 : (K → ℤ) → Submodule S M} {c : K → ℤ} {m : M} (hm : m ∈ 𝓜 c) :
    (fun _ => LocalizedModule.mk m 1 : KH.CechC S ι M 0) ∈ KH.cechZc ι 𝓜 c 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«const_mem_cechZc» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_const_mem_cechZc_8bc8f9a127ff
