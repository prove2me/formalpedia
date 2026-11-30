-- Prove2me | Theorems.hex_e0.hex_3f.Thm_GlobalTheory_T_psh_limit_is_psh
-- name    : GlobalTheory.T.psh_limit_is_psh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:33:17.472036+00:00
-- url     : https://prove2.me/theorems/e03f551d-eb8f-4d11-add6-878e648c7360
-- title:
--   T: psh limit is psh
-- statement:
--   The T construction uses the psh limit is psh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshLimitIsPshStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshLimitIsPshStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPsh
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_46.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPshStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.psh_limit_is_psh : ∀ (D : ℕ) (U : Set (Fin D → ℂ)) (φ : (Fin D → ℂ) → ℝ) (ψ : ℕ → (Fin D → ℂ) → ℝ) (V : ℕ → Set (Fin D → ℂ)), IsOpen U → UpperSemicontinuousOn φ U → (∀ n, ReciprocityTheory.AnForm.A.IsPsh (V n) (ψ n)) → (∀ K : Set (Fin D → ℂ), IsCompact K → K ⊆ U → ∃ N : ℕ, ∃ M : ℝ, ∀ n, N ≤ n → K ⊆ V n ∧ ∀ z ∈ K, ψ n z ≤ M) → (∀ z ∈ U, Filter.Tendsto (fun n => ψ n z) Filter.atTop (nhds (φ z))) → ReciprocityTheory.AnForm.A.IsPsh U φ := by sorry
