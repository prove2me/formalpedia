-- Prove2me | Theorems.hex_e5.hex_f2.Thm_P2M_GlobalTheory_LogDR_ChartMem__Multi_frame_c7e5e62cf64c
-- name    : P2M_GlobalTheory_LogDR_ChartMem__Multi_frame_c7e5e62cf64c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:50:57.233806+00:00
-- url     : https://prove2.me/theorems/e5f22bae-e42b-5e64-87b2-c97791689dd9
-- title:
--   P2 M Global Theory Log DR Chart Mem  Multi frame c7e5e62cf64c: P2 M Global Theory Log DR Chart Mem  Multi frame c7e5e62cf64c
-- statement:
--   The P2 M Global Theory Log DR Chart Mem  Multi frame c7e5e62cf64c construction uses the P2 M Global Theory Log DR Chart Mem  Multi frame c7e5e62cf64c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemChartFormsIff.lean#L37-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemChartFormsIff.lean#L37-L55

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_30.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedgeStatement
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemChartFormsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartMem
variable {K : Type} [Field K]

theorem P2M_GlobalTheory_LogDR_ChartMem__Multi_frame_c7e5e62cf64c {n : ℕ} (x : Fin n → Kˣ) (J : Finset (Fin n)) :
    ∀ (a : ℕ) (v : Fin a → Ω[K⁄ℤ]), (∀ i, v i ∈ Set.range (frame x J)) →
      ∃ (I : Finset (Fin n)) (m : ℤ), (m ≠ 0 → I.card = a) ∧
        ExteriorAlgebra.ιMulti K a v = ((m : K) * ∏ j ∈ I \ J, (x j : K)) • logWedge x I
  := by sorry

alias «GlobalTheory».«LogDR».«ChartMem».«ιMulti_frame» := P2M_GlobalTheory_LogDR_ChartMem__Multi_frame_c7e5e62cf64c
