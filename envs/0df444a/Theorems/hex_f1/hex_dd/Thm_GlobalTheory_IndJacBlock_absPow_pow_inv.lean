-- Prove2me | Theorems.hex_f1.hex_dd.Thm_GlobalTheory_IndJacBlock_absPow_pow_inv
-- name    : GlobalTheory.IndJacBlock.absPow_pow_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:44:19.787143+00:00
-- url     : https://prove2.me/theorems/f1dd30d9-4de7-5eb5-b40d-7a3e876cad0e
-- title:
--   Ind Jac Block: abs Pow pow inv
-- statement:
--   The Ind Jac Block construction uses the abs Pow pow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPairInducedFiltration.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetPairInducedFiltration.lean#L56-L60

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_c3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPairInducedFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.LeviBlockExponentLocal
open GlobalTheory GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.absPow_pow_inv {n : ℕ} (hn : n ≤ 1) {s t : ℂ} (h : n = 1 → t = -s) (x : kˣ) :
    (absPow k s (x ^ n))⁻¹ = absPow k t x ^ n := by sorry
