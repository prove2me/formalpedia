-- Prove2me | Theorems.hex_ed.hex_67.Thm_P2M_GlobalTheory_QFam_E__div_period_eq_7bfb5dfc633b
-- name    : P2M_GlobalTheory_QFam_E__div_period_eq_7bfb5dfc633b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T00:08:51.451946+00:00
-- url     : https://prove2.me/theorems/ed674c5a-33a7-4323-893f-4338094f7856
-- title:
--   P2 M Global Theory QFam E  div period eq 7bfb5dfc633b: P2 M Global Theory QFam E  div period eq 7bfb5dfc633b
-- statement:
--   The P2 M Global Theory QFam E  div period eq 7bfb5dfc633b construction uses the P2 M Global Theory QFam E  div period eq 7bfb5dfc633b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEisensteinDivPeriod.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEisensteinDivPeriod.lean#L13-L19

import Mathlib
import Definitions.hex_9e.hex_11.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGEis
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEisensteinDivPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.QFam

theorem P2M_GlobalTheory_QFam_E__div_period_eq_7bfb5dfc633b {Λ : PeriodPair} {c : ℂ} {τ : ℍ} (h : IsTauOf Λ c τ) (Ω : ℂ) :
    E₄ τ / (Ω * c / (2 * Real.pi * Complex.I)) ^ 4 = 12 * (Λ.g₂ / Ω ^ 4) := by sorry

alias «GlobalTheory».«QFam».«E₄_div_period_eq» := P2M_GlobalTheory_QFam_E__div_period_eq_7bfb5dfc633b
