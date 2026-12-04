-- Prove2me | Theorems.hex_ef.hex_80.Thm_GlobalTheory_T_subst_sub_subst_integral_of_integral_differential
-- name    : GlobalTheory.T.subst_sub_subst_integral_of_integral_differential
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:47:22.223033+00:00
-- url     : https://prove2.me/theorems/ef80bf70-b19f-54c6-8ef0-0bf3c6f57e97
-- title:
--   T: subst sub subst integral of integral differential
-- statement:
--   The T construction uses the subst sub subst integral of integral differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstSubSubstIntegralOfIntegralDifferentialStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstSubSubstIntegralOfIntegralDifferentialStatement.lean#L8-L9

import Mathlib
import Definitions.hex_73.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubSubstIntegralOfIntegralDifferential
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubSubstIntegralOfIntegralDifferentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subst_sub_subst_integral_of_integral_differential : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (σ τ : Type) [Finite σ] (u v : σ → MvPowerSeries (τ) (Fr p k)) (w : σ → MvPowerSeries τ k) (f : MvPowerSeries (σ) (Fr p k)), (∀ i, constantCoeff (u i) = 0) → (∀ i, constantCoeff (v i) = 0) → (∀ i, Red p (u i) (w i)) → (∀ i, Red p (v i) (w i)) → f ∈ quasiInt p k σ → subst u f - subst v f ∈ intBy p k τ p := by sorry
