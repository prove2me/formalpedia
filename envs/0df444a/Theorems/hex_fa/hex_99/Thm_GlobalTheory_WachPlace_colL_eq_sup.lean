-- Prove2me | Theorems.hex_fa.hex_99.Thm_GlobalTheory_WachPlace_colL_eq_sup
-- name    : GlobalTheory.WachPlace.colL_eq_sup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:56:44.724829+00:00
-- url     : https://prove2.me/theorems/fa992e2a-147e-506a-84f5-886ac5326f5e
-- title:
--   Wach Place: col L eq sup
-- statement:
--   The Wach Place construction uses the col L eq sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L135-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L135-L156

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}

theorem GlobalTheory.WachPlace.colL_eq_sup {B : Mx F⟦X⟧ a (a + 1)} {C : Mx F⟦X⟧ 1 (a + 1)} {E : Mx F⟦X⟧ (a + 1) a} (h : C * E = 0)
    (hE : lrank E = a) (hC1 : lrank C = 1) {y : Fin (a + 1) → F⟦X⟧} {m : ℕ} (hy : C.mulVec y = fun _ => X ^ m) :
    colL B = colL (B * E) ⊔ Submodule.span (LaurentSeries F) {vecL (B.mulVec y)} := by sorry
