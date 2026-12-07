-- Prove2me | Theorems.hex_f2.hex_e6.Thm_GlobalTheory_CuspDbl_local_form
-- name    : GlobalTheory.CuspDbl.local_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:37.155704+00:00
-- url     : https://prove2.me/theorems/f2e60f21-9907-506f-87a1-32516adac3ea
-- title:
--   Cusp Dbl: local form
-- statement:
--   The Cusp Dbl construction uses the local form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtLeTwoMulQht.lean#L63-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtLeTwoMulQht.lean#L63-L126

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicHeightBlockDiagonalEmbeddingLeMul
import Definitions.hex_c0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHtLeTwoMulQht
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.CuspDbl
open Metric

theorem GlobalTheory.CuspDbl.local_form {Y : Type} [TopologicalSpace Y] {ht : Y → ℝ} (hht : ∀ y, 0 ≤ ht y) {Ei e : ℂ → Y → ℂ} {σ₀ : ℝ}
    (hE : ∀ s : ℂ, σ₀ < s.re → ∀ y, Ei s y = e s y)
    (hloc : ∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → Y → ℂ), 0 < r ∧
        (∀ s ∈ ball s₁ r, s ≠ s₁ → ∀ y, H s y = (s - s₁) ^ k * Ei s y) ∧
        (∀ y, DifferentiableOn ℂ (fun s => H s y) (ball s₁ r)) ∧
        ContinuousOn (fun x : ℂ × Y => H x.1 x.2) (ball s₁ r ×ˢ Set.univ) ∧
        ∃ (C : ℝ) (N : ℕ), ∀ s ∈ ball s₁ r, ∀ y, ‖H s y‖ ≤ C * ht y ^ N)
    {s₀ : ℂ} {Ψ : Y → ℂ} (hΨ : ∀ y, GlobalTheory.Cont.HolValueAt (fun s => e s y) s₀ (Ψ y)) (s₁ : ℂ) :
    ∃ (k : ℕ) (r C : ℝ) (N : ℕ) (H : ℂ → Y → ℂ), 0 < r ∧ 0 ≤ C ∧ (s₁ = s₀ → k = 0) ∧
      (∀ s ∈ ball s₁ r, (s ≠ s₁ ∨ k = 0) → ∀ y, H s y = (s - s₁) ^ k * (if s = s₀ then Ψ y else Ei s y)) ∧
      (∀ y, DifferentiableOn ℂ (fun s => H s y) (ball s₁ r)) ∧ (∀ s ∈ ball s₁ r, Continuous (H s)) ∧
      (∀ s ∈ ball s₁ r, ∀ y, ‖H s y‖ ≤ C * ht y ^ N) ∧
      ∀ y y', (∀ s : ℂ, σ₀ < s.re → e s y = e s y') → ∀ s ∈ ball s₁ r, H s y = H s y' := by sorry
