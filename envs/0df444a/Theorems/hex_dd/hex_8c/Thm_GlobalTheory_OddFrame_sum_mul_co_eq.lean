-- Prove2me | Theorems.hex_dd.hex_8c.Thm_GlobalTheory_OddFrame_sum_mul_co_eq
-- name    : GlobalTheory.OddFrame.sum_mul_co_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:11.706488+00:00
-- url     : https://prove2.me/theorems/dd8c0f7b-fc94-453f-a04c-c07a37ce2c9c
-- title:
--   Odd Frame: sum mul co eq
-- statement:
--   The Odd Frame construction uses the sum mul co eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTendstoSlashEvaluationMatrixMul.lean#L35-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTendstoSlashEvaluationMatrixMul.lean#L35-L61

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashQExpansionCoeffWidthTransformStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfSumPlusMinusRepsEqZeroStatement
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSubQExpansionPartialSumIsBigOStatement
import Definitions.hex_3a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTendstoSlashEvaluationMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame

theorem GlobalTheory.OddFrame.sum_mul_co_eq {M : ℕ} {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {s : Fin r → SL(2, ℤ)} {w : Fin r → ℤ}
    {F : Fin r → ℍ → ℂ} (hM : 0 < M) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) (hs : IsReps Γ s)
    (hF : ∀ j, Odd (w j) ∧ IsMF Γ (w j) (F j)) (l : Fin r) {a : ℕ} (ha : a < M) (c : Fin r → ℂ)
    (hc : ∀ i, (leadM M s w F).mulVec c i = co M (w l) (F l) (s i) a) (x : SL(2, ℤ)) {n : ℕ} (hn : n < M) :
    ∑ j, c j * co M (w j) (F j) x n = if n = a then co M (w l) (F l) x a else 0 := by sorry
