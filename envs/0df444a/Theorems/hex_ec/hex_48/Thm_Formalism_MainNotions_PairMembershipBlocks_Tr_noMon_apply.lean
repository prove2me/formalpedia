-- Prove2me | Theorems.hex_ec.hex_48.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_noMon_apply
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.noMon_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:49:12.848456+00:00
-- url     : https://prove2.me/theorems/ec48be72-5747-5baa-93ea-41eb8d3fb49e
-- title:
--   Tr: no Mon apply
-- statement:
--   The Tr construction uses the no Mon apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L108-L111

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

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.noMon_apply (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) (b : Fin K) :
    noMon Fr p hk nL mo (x, b) = mo (aVar Fr hk nL x (Fin.natAdd r b)) / lowP Fr p x := by sorry
