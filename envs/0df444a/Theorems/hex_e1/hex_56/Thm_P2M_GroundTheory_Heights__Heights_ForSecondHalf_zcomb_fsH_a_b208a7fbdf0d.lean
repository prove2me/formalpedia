-- Prove2me | Theorems.hex_e1.hex_56.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_zcomb_fsH_a_b208a7fbdf0d
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_zcomb_fsH_a_b208a7fbdf0d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:34:08.121688+00:00
-- url     : https://prove2.me/theorems/e1561729-abe4-5c98-86a0-ac4e186c36ac
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half zcomb fs H a b208a7fbdf0d: P2 M Ground Theory Heights  Heights For Second Half zcomb fs H a b208a7fbdf0d
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half zcomb fs H a b208a7fbdf0d construction uses the P2 M Ground Theory Heights  Heights For Second Half zcomb fs H a b208a7fbdf0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/OfMoriwakiFibreNormPullback.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/OfMoriwakiFibreNormPullback.lean#L33-L38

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
import Theorems.hex_07.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_fsH_a_297a7dfc5f83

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

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_zcomb_fsH_a_b208a7fbdf0d (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) {a : K → ℕ} (ha : A.a = fun k => (a k : ℤ)) (q : ℕ) (k : K) :
    (HermLine.zcomb A (fsH ι) q 1).a k = ((q * a k + 1 : ℕ) : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«zcomb_fsH_a» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_zcomb_fsH_a_b208a7fbdf0d
