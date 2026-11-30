-- Prove2me | Theorems.hex_e9.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_mul__cbc69770f0f6
-- name    : P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_mul__cbc69770f0f6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:31.294803+00:00
-- url     : https://prove2.me/theorems/e9451259-6f83-47f6-b923-f7da49f52928
-- title:
--   P2 M Global Theory Companion Theory Unit FL tw Norm mul  cbc69770f0f6: P2 M Global Theory Companion Theory Unit FL tw Norm mul  cbc69770f0f6
-- statement:
--   The P2 M Global Theory Companion Theory Unit FL tw Norm mul  cbc69770f0f6 construction uses the P2 M Global Theory Companion Theory Unit FL tw Norm mul  cbc69770f0f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L66-L80

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section

theorem P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_mul__cbc69770f0f6 {G : Type*} [Group G] (θ : Monoid.End G) (a b : G)
    (hc : ∀ i j : ℕ, Commute ((θ ^ i) a) ((θ ^ j) b)) (m : ℕ) :
    twNorm θ m (a * b) = twNorm θ m a * twNorm θ m b := by sorry

alias «GlobalTheory».«CompanionTheory».«UnitFL».«twNorm_mul'» := P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_mul__cbc69770f0f6
