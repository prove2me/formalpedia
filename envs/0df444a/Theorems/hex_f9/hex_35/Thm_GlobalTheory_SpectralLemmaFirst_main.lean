-- Prove2me | Theorems.hex_f9.hex_35.Thm_GlobalTheory_SpectralLemmaFirst_main
-- name    : GlobalTheory.SpectralLemmaFirst.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:12:35.732204+00:00
-- url     : https://prove2.me/theorems/f935d881-3e35-5cc3-b992-70fe1a379f97
-- title:
--   Spectral Lemma First: main
-- statement:
--   The Spectral Lemma First construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherFurther.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsFurtherFurther.lean#L5-L20

import Mathlib
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpectralLemmaFirst

theorem GlobalTheory.SpectralLemmaFirst.main : (let d1 : {V ι : Type} → [inst : AddCommGroup V] → [inst_1 : Module ℂ V] → (ι → V →ₗ[ℂ] V) → Subalgebra ℂ (Module.End ℂ V) := @(fun {V ι : Type} [AddCommGroup V] [Module ℂ V] (ρ : ι → V →ₗ[ℂ] V) ↦ Algebra.adjoin ℂ (Set.range ρ)); ∀ {V ι : Type} [inst : AddCommGroup V] [inst_1 : Module ℂ V] {ρ : ι → V →ₗ[ℂ] V} {N : Submodule ℂ V}, (∀ (y : ι), ∀ x ∈ N, (ρ y : V → V) x ∈ N) → ∀ {s : Module.End ℂ V}, s ∈ d1 ρ → ∀ x ∈ N, (s : V → V) x ∈ N) := by sorry
