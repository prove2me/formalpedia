-- Prove2me | Theorems.hex_eb.hex_9d.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_oneT_monomial
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.oneT_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:50:23.170997+00:00
-- url     : https://prove2.me/theorems/eb9d6cbe-f6e2-5bd7-ba3b-e682fcb2ecfa
-- title:
--   Tr: one T monomial
-- statement:
--   The Tr construction uses the one T monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L37-L42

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.oneT_monomial {σ τ Kf : Type} [Field Kf] (e : Module.End Kf (MvPolynomial τ Kf)) (s : σ →₀ ℕ)
    (q : MvPolynomial τ Kf) : oneT e (monomial s q) = monomial s (e q) := by sorry
