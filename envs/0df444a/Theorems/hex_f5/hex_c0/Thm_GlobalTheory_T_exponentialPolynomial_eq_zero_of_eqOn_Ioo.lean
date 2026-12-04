-- Prove2me | Theorems.hex_f5.hex_c0.Thm_GlobalTheory_T_exponentialPolynomial_eq_zero_of_eqOn_Ioo
-- name    : GlobalTheory.T.exponentialPolynomial_eq_zero_of_eqOn_Ioo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:35:28.68113+00:00
-- url     : https://prove2.me/theorems/f5c03f32-508f-59f8-9f3c-295b94976f61
-- title:
--   T: exponential Polynomial eq zero of eq On Ioo
-- statement:
--   The T construction uses the exponential Polynomial eq zero of eq On Ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialEqZeroOfEqOnIooStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialEqZeroOfEqOnIooStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIoo
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIooStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exponentialPolynomial_eq_zero_of_eqOn_Ioo : ∀ (l : List ℂ) (f : ℝ → ℂ), f ∈ expSol l → ∀ s t : ℝ, s < t → (∀ x ∈ Set.Ioo s t, f x = 0) → f = 0 := by sorry
