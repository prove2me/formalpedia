-- Prove2me | Theorems.hex_e4.hex_e4.Thm_GlobalTheory_detRel_of_detRel_lsmul
-- name    : GlobalTheory.detRel_of_detRel_lsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:35.304946+00:00
-- url     : https://prove2.me/theorems/e4e47abc-ec0a-4830-b4a6-cd0a31749fc8
-- title:
--   Global Theory: det Rel of det Rel lsmul
-- statement:
--   The Global Theory construction uses the det Rel of det Rel lsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationOfLsmulShift.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDetRelationOfLsmulShift.lean#L28-L54

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_d3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationOfLsmulShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference

theorem GlobalTheory.detRel_of_detRel_lsmul (C : Type) [Field C] (w : Valuation C ℝ≥0) (ℓ : C)
    (h0 : 0 < w ℓ) (h1 : w ℓ < 1) (p q : ℕ) (F : Submodule C (Fin (p + q) → C))
    (X0 : Submodule w.valuationSubring (Fin (p + q) → C))
    (L : Submodule w.valuationSubring ((Fin (p + q) → C) ⧸ F))
    (M : Submodule w.valuationSubring (Fin (p + q) → C)) (y : ℝ) (d : w.valuationSubring)
    (hd : d ≠ 0)
    (h : DetRel w ℓ F (X0.map (LinearMap.lsmul w.valuationSubring (Fin (p + q) → C) d)) L M y) :
    DetRel w ℓ F X0 L M (y - ((p + q : ℕ) : ℝ) * addVal w ℓ (d : C)) := by sorry
