-- Prove2me | Theorems.hex_ea.hex_93.Thm_GlobalTheory_T_diagonal_uniformizer_box_transform
-- name    : GlobalTheory.T.diagonal_uniformizer_box_transform
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:02.727577+00:00
-- url     : https://prove2.me/theorems/ea9385fd-489b-537c-b76a-852eedcdf581
-- title:
--   T: diagonal uniformizer box transform
-- statement:
--   The T construction uses the diagonal uniformizer box transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransformStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransformStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransform
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransformStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonal_uniformizer_box_transform : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ) (p₁ p₂ : Matrix (Fin n) (Fin d) k) (N : ℕ), 1 ≤ N → (∀ j, p₁ i₀ j = if j = j₀ then 1 else 0) → (∀ i, i ≠ i₀ → p₁ i j₀ = 0) → (∀ i, p₂ i j₀ = 0) → {Y : Matrix (Fin n) (Fin d) k | ((dgl i₀ ϖ).1)ᵀ * Y * (dgl j₀ ϖ⁻¹).1 ∈ box ϖ p₁ (fun _ => N)} = ebox ϖ p₁ (scaledBoxRadiiAtEntry i₀ j₀ N) ∧ {Y : Matrix (Fin n) (Fin d) k | Y * (dgl j₀ ϖ⁻¹).1 ∈ box ϖ p₂ (fun _ => N)} = ebox ϖ p₂ (baseCellRadiiAtColumn j₀ N) := by sorry
