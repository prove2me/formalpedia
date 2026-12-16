-- Prove2me | Theorems.hex_ef.hex_fd.Thm_GlobalTheory_TopRowsQ_redV_eq_of_cong
-- name    : GlobalTheory.TopRowsQ.redV_eq_of_cong
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:28:45.922571+00:00
-- url     : https://prove2.me/theorems/effdb0a0-b7a4-5a01-826b-34dfdd39b5e3
-- title:
--   Top Rows Q: red V eq of cong
-- statement:
--   The Top Rows Q construction uses the red V eq of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimeRowTypeTopRestrictionMulLevelCharEqOne.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimeRowTypeTopRestrictionMulLevelCharEqOne.lean#L13-L35

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_13.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimeRowTypeTopRestrictionMulLevelCharEqOne
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TopRowsQ
open GlobalTheory.TopStep GlobalTheory.Mem.Col2 GlobalTheory.TopLaw

theorem GlobalTheory.TopRowsQ.redV_eq_of_cong {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)} {c : ℕ}
    (hc : 0 < c) {a b : Sp E n} (hb : b ∈ stdAt E n P) (h : (((qOf P : ℕ) : E) ^ c)⁻¹ • (a - b) ∈ stdAt E n P) :
    a ∈ stdAt E n P ∧ redV P a = redV P b := by sorry
