-- Prove2me | Theorems.hex_ec.hex_65.Thm_Formalism_MainNotions_PairMembershipBlocks_Fdig_mul_zero
-- name    : Formalism.MainNotions.PairMembershipBlocks.Fdig_mul_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:42:45.116557+00:00
-- url     : https://prove2.me/theorems/ec6526fb-e701-50e5-86fa-ae4b80f77dea
-- title:
--   Pair Membership Blocks: Fdig mul zero
-- statement:
--   The Pair Membership Blocks construction uses the Fdig mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L167-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L167-L194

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
variable (j0 : ZMod J) (m0 a0 : Fin r) (hP : 0 < Dt.P j0 m0) (rho : (ZMod J × Fin r) × Fin r → ℕ)
include hP

theorem Formalism.MainNotions.PairMembershipBlocks.Fdig_mul_zero (h : rho ((j0, m0), a0) = 0) (H : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) :
    Dt.Fdig rho (X (⟨j0, Sum.inr m0⟩, a0) * H) =
      X (Dt.liftVar (⟨j0, Sum.inr m0⟩, a0)) * Dt.Fdig (Function.update rho ((j0, m0), a0) (Dt.P j0 m0 - 1)) H := by sorry
