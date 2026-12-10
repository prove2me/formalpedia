-- Prove2me | Theorems.hex_e5.hex_43.Thm_Formalism_MainNotions_PairMembershipBlocks_Pof_inr
-- name    : Formalism.MainNotions.PairMembershipBlocks.Pof_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T08:19:44.711816+00:00
-- url     : https://prove2.me/theorems/e54360e3-6314-5567-a993-b8005d8c2798
-- title:
--   Pair Membership Blocks: Pof inr
-- statement:
--   The Pair Membership Blocks construction uses the Pof inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L15-L15

import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.PairMembershipBlocks.Pof_inr (j0 : ZMod J) (m0 a0 : Fin r) : Pof Dt (⟨j0, Sum.inr m0⟩, a0) = Dt.P j0 m0 := by sorry
