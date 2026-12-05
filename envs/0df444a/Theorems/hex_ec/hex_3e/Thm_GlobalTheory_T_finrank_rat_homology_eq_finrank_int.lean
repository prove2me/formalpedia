-- Prove2me | Theorems.hex_ec.hex_3e.Thm_GlobalTheory_T_finrank_rat_homology_eq_finrank_int
-- name    : GlobalTheory.T.finrank_rat_homology_eq_finrank_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:30:49.005265+00:00
-- url     : https://prove2.me/theorems/ec3eaae5-f2dc-5be3-95a3-5f8a6bdc6c0c
-- title:
--   T: finrank rat homology eq finrank int
-- statement:
--   The T construction uses the finrank rat homology eq finrank int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRatHomologyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRatHomologyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_16.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRatHomology
import Mathlib
import Definitions.hex_9a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRatHomologyStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_rat_homology_eq_finrank_int : ∀ (C : CochainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ), Module.Finite ℤ (C.homology n) → Module.finrank ℚ ((((ModuleCat.extendScalars (Int.castRingHom ℚ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homology n) = Module.finrank ℤ (C.homology n) := by sorry
