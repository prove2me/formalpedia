-- Prove2me | Theorems.hex_e2.hex_87.Thm_GlobalTheory_OddFrame_IsMF_slash_mul
-- name    : GlobalTheory.OddFrame.IsMF.slash_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:49.431162+00:00
-- url     : https://prove2.me/theorems/e287d2f9-027a-4f12-a016-6cda9e81c4b8
-- title:
--   Is MF: slash mul
-- statement:
--   The Is MF construction uses the slash mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexOfGammaLe.lean#L63-L65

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

theorem GlobalTheory.OddFrame.IsMF.slash_mul {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (h : IsMF Γ k f) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (x : SL(2, ℤ)) : f ∣[k] (γ * x) = f ∣[k] x := by sorry
