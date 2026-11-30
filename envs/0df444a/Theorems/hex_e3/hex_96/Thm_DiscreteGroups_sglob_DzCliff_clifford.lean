-- Prove2me | Theorems.hex_e3.hex_96.Thm_DiscreteGroups_sglob_DzCliff_clifford
-- name    : DiscreteGroups.sglob.DzCliff.clifford
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:27:06.414066+00:00
-- url     : https://prove2.me/theorems/e39616a2-1841-4908-9532-700a2608c49a
-- title:
--   Dz Cliff: clifford
-- statement:
--   The Dz Cliff construction uses the clifford property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EigTranslate.lean#L31-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EigTranslate.lean#L31-L192

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
import Definitions.hex_33.hex_ce.Def_Development_DiscreteGroups_GlobalIrreducibility_EigTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem DiscreteGroups.sglob.DzCliff.clifford (ρ : Representation ℂ W V) (hρ : ρ.IsIrreducible) (I : Subgroup W) [hI : I.Normal] (φ : W)
    (q n : ℕ) (hn : finrank ℂ V = n) (hpos : 0 < n)
    (hgen : ∀ σ : W, ∃ k : ℤ, ∃ t ∈ I, σ = φ ^ k * t)
    (hcomm : ∀ s ∈ I, ∀ t ∈ I, ρ s * ρ t = ρ t * ρ s)
    (hfrob : ∀ t ∈ I, ρ (φ * t * φ⁻¹) = ρ t ^ q) :
    ∃ (η : W → ℂ) (u : V) (c : ℂ), u ≠ 0 ∧ (∀ t ∈ I, ρ t u = η t • u) ∧ ρ (φ ^ n) u = c • u ∧
      (∀ t ∈ I, (ρ t).charpoly = ∏ j ∈ Finset.range n, (X - C (η t ^ q ^ j))) ∧
      (∀ t ∈ I, η t ^ q ^ n = η t) ∧
      (∀ k, 0 < k → k < n → ∃ t ∈ I, η t ^ q ^ k ≠ η t) := by sorry
