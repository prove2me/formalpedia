-- Prove2me | Theorems.hex_eb.hex_4b.Thm_P2M_GlobalTheory_Count_Cartan_rank_add_le__5bfc90cac37b
-- name    : P2M_GlobalTheory_Count_Cartan_rank_add_le__5bfc90cac37b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:10:12.47027+00:00
-- url     : https://prove2.me/theorems/eb4ba5b6-173d-59a4-8a7b-e4579901695a
-- title:
--   P2 M Global Theory Count Cartan rank add le  5bfc90cac37b: P2 M Global Theory Count Cartan rank add le  5bfc90cac37b
-- statement:
--   The P2 M Global Theory Count Cartan rank add le  5bfc90cac37b construction uses the P2 M Global Theory Count Cartan rank add le  5bfc90cac37b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L144-L150

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}

theorem P2M_GlobalTheory_Count_Cartan_rank_add_le__5bfc90cac37b (A B : Matrix (Fin n) (Fin n) ℂ) : (A + B).rank ≤ A.rank + B.rank := by sorry

alias «GlobalTheory».«Count».«Cartan».«rank_add_le'» := P2M_GlobalTheory_Count_Cartan_rank_add_le__5bfc90cac37b
