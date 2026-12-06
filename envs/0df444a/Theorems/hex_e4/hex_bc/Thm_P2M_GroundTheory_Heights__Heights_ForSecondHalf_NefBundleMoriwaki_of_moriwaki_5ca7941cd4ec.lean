-- Prove2me | Theorems.hex_e4.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NefBundleMoriwaki_of_moriwaki_5ca7941cd4ec
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_NefBundleMoriwaki_of_moriwaki_5ca7941cd4ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:33:55.075506+00:00
-- url     : https://prove2.me/theorems/e4bcc5f6-20f6-5d2f-9b98-c64f259b0199
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Nef Bundle Moriwaki of moriwaki 5ca7941cd4ec: P2 M Ground Theory Heights  Heights For Second Half Nef Bundle Moriwaki of moriwaki 5ca7941cd4ec
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Nef Bundle Moriwaki of moriwaki 5ca7941cd4ec construction uses the P2 M Ground Theory Heights  Heights For Second Half Nef Bundle Moriwaki of moriwaki 5ca7941cd4ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/OfMoriwakiFibreNormPullback.lean#L213-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/OfMoriwakiFibreNormPullback.lean#L213-L285

import Mathlib
import Definitions.hex_44.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConjInvariantHZcomb
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_ad.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialShift
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_62.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHSFull
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_22.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootGridLower
import Definitions.hex_62.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGridSeparation
import Definitions.hex_58.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNormalLocusRep
import Definitions.hex_7c.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormBound
import Definitions.hex_40.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjAvoidingForm
import Definitions.hex_78.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreArith
import Definitions.hex_aa.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRepresentatives
import Definitions.hex_ce.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAvoidFormFinite
import Definitions.hex_2a.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreNormMax
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_a0.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiFibreNormPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_NefBundleMoriwaki_of_moriwaki_5ca7941cd4ec (hM : MoriwakiHSStatement) (hPk : PackingStatement) : ArithmeticHilbertSamuelUpperBound := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«NefBundleMoriwaki».«of_moriwaki» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_NefBundleMoriwaki_of_moriwaki_5ca7941cd4ec
