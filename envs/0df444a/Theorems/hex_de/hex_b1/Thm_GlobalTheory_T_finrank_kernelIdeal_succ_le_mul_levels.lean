-- Prove2me | Theorems.hex_de.hex_b1.Thm_GlobalTheory_T_finrank_kernelIdeal_succ_le_mul_levels
-- name    : GlobalTheory.T.finrank_kernelIdeal_succ_le_mul_levels
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:46.700374+00:00
-- url     : https://prove2.me/theorems/deb1057e-0e78-5a41-a551-619ad1883726
-- title:
--   T: finrank kernel Ideal succ le mul levels
-- statement:
--   The T construction uses the finrank kernel Ideal succ le mul levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKernelIdealSuccLeMulLevelsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKernelIdealSuccLeMulLevelsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fd.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealSuccLeMulLevels
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_03.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKernelIdealSuccLeMulLevelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_kernelIdeal_succ_le_mul_levels : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G : PDivGroup p k) (u : G ⟶ G) (n : ℕ), Module.finrank k (G.A (n + 1) ⧸ kerIdeal (u.app (n + 1))) ≤ Module.finrank k (G.A 1 ⧸ kerIdeal (u.app 1)) * Module.finrank k (G.A n ⧸ kerIdeal (u.app n)) := by sorry
