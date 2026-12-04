-- Prove2me | Theorems.hex_e0.hex_87.Thm_UpperTheory_exists_subbundle_cokernel_frame
-- name    : UpperTheory.exists_subbundle_cokernel_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:16.584516+00:00
-- url     : https://prove2.me/theorems/e0871eb4-0701-5eae-afae-7724491ba5ff
-- title:
--   Upper Theory: exists subbundle cokernel frame
-- statement:
--   The Upper Theory construction uses the exists subbundle cokernel frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSubbundleCokernelFrame.lean#L26-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSubbundleCokernelFrame.lean#L26-L86

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_05.hex_b3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSubbundleCokernelFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)

theorem UpperTheory.exists_subbundle_cokernel_frame :
    ∀ (X : Scheme.{0}) (E : X.Modules) (m r : ℕ) (e : Fin m ⊕ Fin r → Γ(E, ⊤)) (a : Fin m → Fin r → Γ(X, ⊤)),
        IsFrame e → ∃ N : GlobalTheory.VB.Sub E, IsFrame (fun k => (cokernel.π N.incl).app ⊤ (e (Sum.inr k))) ∧
          ∀ i, (cokernel.π N.incl).app ⊤ (e (Sum.inl i)) = ∑ k, a i k • (cokernel.π N.incl).app ⊤ (e (Sum.inr k)) := by sorry
