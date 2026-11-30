-- Prove2me | Theorems.hex_fa.hex_d1.Thm_GlobalTheory_CompanionTheory_TwUnfold_twConj_map_mul
-- name    : GlobalTheory.CompanionTheory.TwUnfold.twConj_map_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:17:58.676493+00:00
-- url     : https://prove2.me/theorems/fad12688-1b37-5a41-8eac-6b715aea3de7
-- title:
--   Tw Unfold: tw Conj map mul
-- statement:
--   The Tw Unfold construction uses the tw Conj map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelNeTop.lean#L35-L38

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R : Type*} [Group G] [Group R]

theorem GlobalTheory.CompanionTheory.TwUnfold.twConj_map_mul (ι : R →* G) (θ : Monoid.End G) (θR : Monoid.End R) (hθ : ∀ r, ι (θR r) = θ (ι r))
    (r d : R) (x : G) : twConj θ (ι r * x) (ι d) = twConj θ x (ι (twConj θR r d)) := by sorry
