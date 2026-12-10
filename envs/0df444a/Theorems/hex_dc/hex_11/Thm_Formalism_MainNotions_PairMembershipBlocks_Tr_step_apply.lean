-- Prove2me | Theorems.hex_dc.hex_11.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_step_apply
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.step_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:47:11.680488+00:00
-- url     : https://prove2.me/theorems/dc11f841-ad5d-5da7-a576-b1bbb526a1cc
-- title:
--   Tr: step apply
-- statement:
--   The Tr construction uses the step apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L131-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L131-L141

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
  (c0 : Fin (r + K))
include hx0

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.step_apply (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) (c : Fin (r + K)) :
    (mo + Finsupp.single (aVar Fr hk nL x0 c0) 1 : TV n' (m + 1) →₀ ℕ) (aVar Fr hk nL x c) =
      mo (aVar Fr hk nL x c) + if (x, c) = (x0, c0) then 1 else 0 := by sorry
