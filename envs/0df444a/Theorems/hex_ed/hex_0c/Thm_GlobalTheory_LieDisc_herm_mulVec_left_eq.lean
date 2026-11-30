-- Prove2me | Theorems.hex_ed.hex_0c.Thm_GlobalTheory_LieDisc_herm_mulVec_left_eq
-- name    : GlobalTheory.LieDisc.herm_mulVec_left_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:07.504724+00:00
-- url     : https://prove2.me/theorems/ed0c4194-8b72-4f39-9f67-03cf6fb58f16
-- title:
--   Lie Disc: herm mul Vec left eq
-- statement:
--   The Lie Disc construction uses the herm mul Vec left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointMemEndLattice.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdjointMemEndLattice.lean#L22-L27

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointMemEndLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieDisc
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LieDisc.herm_mulVec_left_eq (G Y : Matrix (Fin r) (Fin r) E) (hG : G.det ≠ 0) (x y : Fin r → E) :
    herm G (Y *ᵥ x) y = herm G x (hAdj G Y *ᵥ y) := by sorry
