-- Prove2me | Theorems.hex_fb.hex_20.Thm_GlobalTheory_CompanionTheory_FixInj_idemSum_mul_teichmuller
-- name    : GlobalTheory.CompanionTheory.FixInj.idemSum_mul_teichmuller
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:44.017368+00:00
-- url     : https://prove2.me/theorems/fb20f55c-4554-56fd-a86c-71578935f9a7
-- title:
--   Fix Inj: idem Sum mul teichmuller
-- statement:
--   The Fix Inj construction uses the idem Sum mul teichmuller property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentSumInjective.lean#L46-L66

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.FixInj.idemSum_mul_teichmuller (A : PAlg l) (n : ℕ) [NeZero (l ^ n)] (e : ZMod (l ^ n) → A.A)
    (he : CompleteOrthogonalIdempotents e) (a : ZMod (l ^ n)) (z : A.A) :
    A.idemSum n e * Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n})
        (WittVector.teichmuller l (e a * z)) =
      (a.val : A.Wn n) * Ideal.Quotient.mk (Ideal.span {(l : A.W) ^ n})
        (WittVector.teichmuller l (e a * z)) := by sorry
