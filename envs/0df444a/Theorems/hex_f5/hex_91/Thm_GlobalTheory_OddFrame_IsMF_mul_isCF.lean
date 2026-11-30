-- Prove2me | Theorems.hex_f5.hex_91.Thm_GlobalTheory_OddFrame_IsMF_mul_isCF
-- name    : GlobalTheory.OddFrame.IsMF.mul_isCF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:15.555159+00:00
-- url     : https://prove2.me/theorems/f59108d4-2106-41e5-a8f5-2f41996c5998
-- title:
--   Is MF: mul is CF
-- statement:
--   The Is MF construction uses the mul is CF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L111-L117

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.IsMF.mul_isCF {Γ : Subgroup SL(2, ℤ)} {k l m : ℤ} {f g : ℍ → ℂ} (hf : IsMF Γ k f) (hg : IsCF Γ l g)
    (hm : m = k + l) : IsCF Γ m (f * g) := by sorry
