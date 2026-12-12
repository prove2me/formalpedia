-- Prove2me | Theorems.hex_e7.hex_83.Thm_Formalism_MainNotions_PairMembershipBlocks_valS_congr_supp
-- name    : Formalism.MainNotions.PairMembershipBlocks.valS_congr_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:42.407563+00:00
-- url     : https://prove2.me/theorems/e783f22f-7bd7-52a0-9113-cf0a45f71f35
-- title:
--   Pair Membership Blocks: val S congr supp
-- statement:
--   The Pair Membership Blocks construction uses the val S congr supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValSCongrSupp.lean#L12-L28

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics

theorem Formalism.MainNotions.PairMembershipBlocks.valS_congr_supp {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S S' L : Set ι)
    (A : MvPolynomial (ι × Fin n) R) (hA : A ∈ supported R {v : ι × Fin n | v.1 ∈ L})
    (h : ∀ y ∈ L, y ∈ S ↔ y ∈ S') : valS LL S A = valS LL S' A := by sorry
