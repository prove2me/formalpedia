-- Prove2me | Theorems.hex_f5.hex_55.Thm_Formalism_MainNotions_PairMembershipBlocks_Fdig_der_ex
-- name    : Formalism.MainNotions.PairMembershipBlocks.Fdig_der_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:39:22.864152+00:00
-- url     : https://prove2.me/theorems/f555900e-86f4-5e46-9809-7cdb66c7196b
-- title:
--   Pair Membership Blocks: Fdig der ex
-- statement:
--   The Pair Membership Blocks construction uses the Fdig der ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L345-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L345-L366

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

theorem Formalism.MainNotions.PairMembershipBlocks.Fdig_der_ex (hP : ∀ j m, 0 < Dt.P j m) (v0 : TL J Dt.nL r × Fin r) (rho : (ZMod J × Fin r) × Fin r → ℕ) :
    ∃ (c1 c2 c3 : KK O) (rho1 rho2 : (ZMod J × Fin r) × Fin r → ℕ), (c2 ≠ 0 → Dt.trueLet.vec v0.1 = true) ∧
      ∀ H, Dt.Fdig rho (pderiv v0 H) = c1 • Dt.Fdig rho1 H +
        c2 • (X (Dt.liftVar v0) * pderiv (Dt.liftVar v0) (Dt.Fdig rho1 H)) +
        c3 • pderiv (Dt.liftVar v0) (Dt.Fdig rho2 H) := by sorry
