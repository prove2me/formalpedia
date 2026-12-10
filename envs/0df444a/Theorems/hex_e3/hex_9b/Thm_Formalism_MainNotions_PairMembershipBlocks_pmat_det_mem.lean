-- Prove2me | Theorems.hex_e3.hex_9b.Thm_Formalism_MainNotions_PairMembershipBlocks_pmat_det_mem
-- name    : Formalism.MainNotions.PairMembershipBlocks.pmat_det_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:32:11.515954+00:00
-- url     : https://prove2.me/theorems/e39b7faf-be44-5542-ad24-77137c70c43b
-- title:
--   Pair Membership Blocks: pmat det mem
-- statement:
--   The Pair Membership Blocks construction uses the pmat det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PmatDetMem.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/PmatDetMem.lean#L23-L31

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_55.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PmatDetMem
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.PairMembershipBlocks.pmat_det_mem (R : Type) [CommRing R] {n' r k : ℕ} (hrk : r ≤ k) (A : Fin r → Fin n') (P : Fin r → ℕ)
    (hA : ∀ l, Even (A l).val) :
    (pmat R hrk A P).det ∈ supported R {v : TV n' k | v.2.val < r ∧ Even v.1.val} := by sorry
