-- Prove2me | Theorems.hex_df.hex_18.Thm_GlobalTheory_Per_AinfComplete_coeff_pow_eq_zero
-- name    : GlobalTheory.Per.AinfComplete.coeff_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:00.707752+00:00
-- url     : https://prove2.me/theorems/df18cabe-2239-5331-b184-c1b9f2eb36d6
-- title:
--   Ainf Complete: coeff pow eq zero
-- statement:
--   The Ainf Complete construction uses the coeff pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L194-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NilpotentOfNotIsUnit.lean#L194-L197

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

theorem GlobalTheory.Per.AinfComplete.coeff_pow_eq_zero {y : Perfection R p} {m : ℕ} (hm : Perfection.coeff R p 0 y ^ m = 0)
    (n N : ℕ) (hN : p ^ n * m ≤ N) : Perfection.coeff R p n y ^ N = 0 := by sorry
