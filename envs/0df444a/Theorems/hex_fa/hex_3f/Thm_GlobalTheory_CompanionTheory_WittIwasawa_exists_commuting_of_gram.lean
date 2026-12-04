-- Prove2me | Theorems.hex_fa.hex_3f.Thm_GlobalTheory_CompanionTheory_WittIwasawa_exists_commuting_of_gram
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.exists_commuting_of_gram
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:29:46.511527+00:00
-- url     : https://prove2.me/theorems/fa3f7eda-37b6-5295-9296-4df69d3c8f5f
-- title:
--   Witt Iwasawa: exists commuting of gram
-- statement:
--   The Witt Iwasawa construction uses the exists commuting of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L74-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L74-L95

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V]

theorem GlobalTheory.CompanionTheory.WittIwasawa.exists_commuting_of_gram {α : Type*} (T : V →ₗ[ℂ] V)
    (hT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hT2 : ∀ x, T (T x) = x) (f g : α → V)
    (h1 : ∀ a b, ⟪f a, f b⟫_ℂ = ⟪g a, g b⟫_ℂ)
    (h2 : ∀ a b, ⟪f a, T (f b)⟫_ℂ = ⟪g a, T (g b)⟫_ℂ) :
    ∃ u : V →ₗ[ℂ] V, (∀ x y, ⟪u x, u y⟫_ℂ = ⟪x, y⟫_ℂ) ∧ (∀ x, u (T x) = T (u x)) ∧
      ∀ a, u (f a) = g a := by sorry
