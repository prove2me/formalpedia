-- Prove2me | Theorems.hex_f4.hex_b8.Thm_GlobalTheory_UnRepCheck_suppSplit_kill
-- name    : GlobalTheory.UnRepCheck.suppSplit_kill
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:57.535008+00:00
-- url     : https://prove2.me/theorems/f4b8983a-ef0c-5fcb-8954-9622fe4cd8af
-- title:
--   Un Rep Check: supp Split kill
-- statement:
--   The Un Rep Check construction uses the supp Split kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L112-L123

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]

theorem GlobalTheory.UnRepCheck.suppSplit_kill (c : E ≃ₐ[F] E) {n N : ℕ} {h : Matrix (Fin n) (Fin n) (RA F E)} (hh : SuppSplit c N h)
    (a : FiniteAdeleRing (𝓞 F) F) (ha : ∀ v, SplitPl c v → (N : 𝓞 F) ∉ v.asIdeal → a v = 0) :
    (a ⊗ₜ[F] (1 : E)) • (h - 1) = 0 := by sorry
