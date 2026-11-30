-- Prove2me | Theorems.hex_f7.hex_c8.Thm_P2M_GlobalTheory_T_tendsto_const_pow_mul_pow_pow_zero__0d227c66ebf6
-- name    : P2M_GlobalTheory_T_tendsto_const_pow_mul_pow_pow_zero__0d227c66ebf6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:11.37748+00:00
-- url     : https://prove2.me/theorems/f7c8b270-97bc-59a7-8f2d-d05fd854fd9b
-- title:
--   P2 M Global Theory T tendsto const pow mul pow pow zero  0d227c66ebf6: P2 M Global Theory T tendsto const pow mul pow pow zero  0d227c66ebf6
-- statement:
--   The P2 M Global Theory T tendsto const pow mul pow pow zero  0d227c66ebf6 construction uses the P2 M Global Theory T tendsto const pow mul pow pow zero  0d227c66ebf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoConstPowMulPowPowZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TendstoConstPowMulPowPowZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c5.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZero
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TendstoConstPowMulPowPowZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_tendsto_const_pow_mul_pow_pow_zero__0d227c66ebf6 : ∀ (C r : ℝ) (l : ℕ), 0 ≤ C → 0 ≤ r → r < 1 → 2 ≤ l → Tendsto (fun n : ℕ => C ^ n * r ^ (l ^ n)) atTop (𝓝 0) := by sorry

alias «GlobalTheory».«T».«tendsto_const_pow_mul_pow_pow_zero'» := P2M_GlobalTheory_T_tendsto_const_pow_mul_pow_pow_zero__0d227c66ebf6
