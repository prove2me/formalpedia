-- Prove2me | Theorems.hex_dd.hex_f1.Thm_GlobalTheory_ShFam_OrbitLimit_eventually_imTop
-- name    : GlobalTheory.ShFam.OrbitLimit.eventually_imTop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:17:41.660233+00:00
-- url     : https://prove2.me/theorems/ddf183b9-edf3-5989-a55a-148d733cd707
-- title:
--   Orbit Limit: eventually im Top
-- statement:
--   The Orbit Limit construction uses the eventually im Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L16-L17

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitLimit

theorem GlobalTheory.ShFam.OrbitLimit.eventually_imTop (T : ℝ) : ∀ᶠ w in imTop, T < w.im := by sorry
