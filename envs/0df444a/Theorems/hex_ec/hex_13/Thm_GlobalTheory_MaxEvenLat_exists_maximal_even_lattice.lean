-- Prove2me | Theorems.hex_ec.hex_13.Thm_GlobalTheory_MaxEvenLat_exists_maximal_even_lattice
-- name    : GlobalTheory.MaxEvenLat.exists_maximal_even_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:46:30.757749+00:00
-- url     : https://prove2.me/theorems/ec1346c9-a617-4ebe-8030-71a2d3c7b18c
-- title:
--   Max Even Lat: exists maximal even lattice
-- statement:
--   The Max Even Lat construction uses the exists maximal even lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L59-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L59-L232

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.MaxEvenLat
open Formalism.UG

theorem GlobalTheory.MaxEvenLat.exists_maximal_even_lattice : ∀ (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (σ : A →+* A), (∀ a, σ (σ a) = a) →
    ∀ R : Subring A, IsCompact (R : Set A) → IsOpen (R : Set A) → (∀ a ∈ R, σ a ∈ R) → (∀ a : A, ∃ N : ℕ, N ≠ 0 ∧ (N : A) * a ∈ R) →
    (∀ N : ℕ, N ≠ 0 → IsUnit (N : A)) →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) A), (∀ i j, σ (J j i) = J i j) → IsUnit J.det →
    ∃ L : Submodule R (Fin n → A), L.FG ∧ IsOpen (L : Set (Fin n → A)) ∧ IsCompact (L : Set (Fin n → A)) ∧
      (∀ u ∈ L, ∀ v ∈ L, Formalism.UG.hform σ J u v ∈ R) ∧ (∀ u ∈ L, ∃ b ∈ R, Formalism.UG.hform σ J u u = b + σ b) ∧
      ∀ x : Fin n → A, Formalism.UG.hform σ J x x = 0 → (∀ v ∈ L, Formalism.UG.hform σ J x v ∈ R) → x ∈ L := by sorry
