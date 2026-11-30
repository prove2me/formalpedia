-- Prove2me | Theorems.hex_ff.hex_e5.Thm_GlobalTheory_CuspGeneric_MirCol_colEquiv_mem
-- name    : GlobalTheory.CuspGeneric.MirCol.colEquiv_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:06:53.900939+00:00
-- url     : https://prove2.me/theorems/ffe5ec72-5fd4-54c4-886c-8848ba227fc5
-- title:
--   Mir Col: col Equiv mem
-- statement:
--   The Mir Col construction uses the col Equiv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L171-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L171-L181

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric
open GlobalTheory.CuspGeneric.MirCol
variable {E : Type} [Field E] [NumberField E] {a k : ℕ}

theorem GlobalTheory.CuspGeneric.MirCol.colEquiv_mem (γ : GL (Fin a) E)
    (hγ : ∀ i l : Fin a, k ≤ (i : ℕ) → γ.val i l = (1 : Matrix (Fin a) (Fin a) E) i l)
    (x : UnipotentBlockColumnIndex a k k → Ad E) : colAct (ratGL E a γ).val x ∈ ratV E (UnipotentBlockColumnIndex a k k) ↔ x ∈ ratV E (UnipotentBlockColumnIndex a k k) := by sorry
