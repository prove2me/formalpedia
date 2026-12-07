-- Prove2me | Theorems.hex_e6.hex_6e.Thm_GlobalTheory_ThK_CoinvFin_exists_finiteDimensional
-- name    : GlobalTheory.ThK.CoinvFin.exists_finiteDimensional
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:13.176064+00:00
-- url     : https://prove2.me/theorems/e66e5e20-cad2-5b05-b6bf-df03d6ab6492
-- title:
--   Coinv Fin: exists finite Dimensional
-- statement:
--   The Coinv Fin construction uses the exists finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L181-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimensional.lean#L181-L228

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimensional
import Theorems.hex_9e.hex_8b.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_finiteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Topology GlobalTheory.PRep
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CoinvFin
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ThK.CoinvFin.exists_finiteDimensional {G₂ : Type} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    {U P Z J : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup P] [Module ℂ P] [AddCommGroup Z] [Module ℂ Z] [Finite J]
    (π : Representation ℂ G₂ U) (ω₁ : Representation ℂ G P) (ω₂ : Representation ℂ G₂ P) (ζ : Representation ℂ G Z)
    (b : U →ₗ[ℂ] P →ₗ⋆[ℂ] Z) (D : J → Submodule ℂ P) (hπ : IsAdmissible π)
    (h1 : ∀ j g, ∀ s ∈ D j, ω₁ g s ∈ D j)
    (eq1 : ∀ g u s, ζ g (b u s) = b u (ω₁ g s)) (eq2 : ∀ h u s, b (π h u) (ω₂ h s) = b u s)
    (sm1 : ∀ j, ∀ s ∈ D j, IsOpen (stab ω₁ s : Set G)) (sm2 : ∀ j, ∀ s ∈ D j, IsOpen (stab ω₂ s : Set G₂))
    (K₀ : Subgroup G₂) (ho : IsOpen (K₀ : Set G₂)) (hc : IsCompact (K₀ : Set G₂))
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (fg : ∀ j, ∃ A : Set P, A.Finite ∧ (∀ a ∈ A, a ∈ D j) ∧ ∀ s ∈ D j, (∀ k ∈ K, ω₁ k s = s) →
      s ∈ Submodule.span ℂ {x | ∃ a ∈ A, ∃ h, x = ω₂ h a}) :
    ∃ W : Submodule ℂ Z, FiniteDimensional ℂ W ∧
      ∀ x ∈ Submodule.span ℂ {x | ∃ j u, ∃ s ∈ D j, x = b u s}, (∀ k ∈ K, ζ k x = x) → x ∈ W := by sorry
