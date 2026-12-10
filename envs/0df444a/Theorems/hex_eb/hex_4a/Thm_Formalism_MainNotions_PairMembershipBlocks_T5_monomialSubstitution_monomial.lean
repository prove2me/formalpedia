-- Prove2me | Theorems.hex_eb.hex_4a.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_monomialSubstitution_monomial
-- name    : Formalism.MainNotions.PairMembershipBlocks.T5.monomialSubstitution_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:10:13.915708+00:00
-- url     : https://prove2.me/theorems/eb4addd1-9581-5a0d-a340-81897f902995
-- title:
--   T5: monomial Substitution monomial
-- statement:
--   The T5 construction uses the monomial Substitution monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TensZeroRight.lean#L84-L89

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.PairMembershipBlocks.T5.monomialSubstitution_monomial (mo : TV n' (m + 1) →₀ ℕ) (c : KK O) :
    levP Fr p hk nL (monomial mo c) = monomial (plMon Fr p hk nL mo) c := by sorry
