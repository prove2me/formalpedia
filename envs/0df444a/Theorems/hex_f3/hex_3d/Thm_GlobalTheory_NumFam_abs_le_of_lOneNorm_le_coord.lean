-- Prove2me | Theorems.hex_f3.hex_3d.Thm_GlobalTheory_NumFam_abs_le_of_lOneNorm_le_coord
-- name    : GlobalTheory.NumFam.abs_le_of_lOneNorm_le_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:13:57.842161+00:00
-- url     : https://prove2.me/theorems/f33d5342-1685-55cc-9f60-4921c1c87401
-- title:
--   Num Fam: abs le of l One Norm le coord
-- statement:
--   The Num Fam construction uses the abs le of l One Norm le coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NumericalFamilyShapeGaps.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NumericalFamilyShapeGaps.lean#L22-L29

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.NumFam

theorem GlobalTheory.NumFam.abs_le_of_lOneNorm_le_coord {n : ℕ} (ν : Fin n → ℤ) (q0 : ℕ) (h : n1 ν ≤ q0) (a : Fin n) : |(ν a : ℝ)| ≤ q0 := by sorry
