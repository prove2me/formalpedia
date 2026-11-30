-- Prove2me | Theorems.hex_fe.hex_2d.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_vanish
-- name    : PositivityTheory.Rg.Sw.AbsSt.Vac.vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:13:19.559131+00:00
-- url     : https://prove2.me/theorems/fe2d5b84-6c4a-50f0-b2f5-feab51291442
-- title:
--   Vac: vanish
-- statement:
--   The Vac construction uses the vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L76-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L76-L97

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
include hB hs

theorem PositivityTheory.Rg.Sw.AbsSt.Vac.vanish {j : ℕ} (hj : j < k₀) (hP : PJ Γ T s₀ B E cz j) (hd1 : ContinuousAt d1 s₀) (hcz0 : cz 0 ≠ 0)
    (hΛlin : ∀ l ∈ Λ, ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F')
    (hΛcont : ∀ l ∈ Λ, ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) →
      (∀ g, DifferentiableOn ℂ (F · g) B) → (∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, F z (γ * g) = F z g) → ContinuousAt (fun z => l (F z)) s₀)
    (hΛloc : ∀ l ∈ Λ, ∃ H : ℂ → ℂ, ContinuousAt H s₀ ∧ H s₀ = l I1 ∧
      ∀ᶠ z in 𝓝[≠] s₀, l (E z) = (z - s₀) ^ k₀ * d1 z * H z)
    (hTsing : ∀ F, Continuous F → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) → (∀ l ∈ Λ, l F = 0) → ∀ g, T F g = 0) :
    ∀ g, ehat E s₀ j s₀ g = 0 := by sorry
