-- Prove2me | Theorems.hex_fb.hex_48.Thm_GlobalTheory_PsiLemmaCompare_deltaInv_mul
-- name    : GlobalTheory.PsiLemmaCompare.deltaInv_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:19.84963+00:00
-- url     : https://prove2.me/theorems/fb48da38-70b5-43f6-95c6-e0c2b1b97a92
-- title:
--   Psi Lemma Compare: delta Inv mul
-- statement:
--   The Psi Lemma Compare construction uses the delta Inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L232-L238

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]

theorem GlobalTheory.PsiLemmaCompare.deltaInv_mul {x y : k⸨X⸩} (hx : FrobeniusBinomialReduction.DeltaInv k l x) (hy : FrobeniusBinomialReduction.DeltaInv k l y) :
    FrobeniusBinomialReduction.DeltaInv k l (x * y) := by sorry
