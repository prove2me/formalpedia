-- Prove2me | Theorems.hex_f0.hex_0c.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_step
-- name    : PositivityTheory.Rg.Sw.AbsSt.Vac.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:16:43.291633+00:00
-- url     : https://prove2.me/theorems/f00c7053-80a9-597a-b73f-50b52a56c4ce
-- title:
--   Vac: step
-- statement:
--   The Vac construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L100-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean#L100-L155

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

theorem PositivityTheory.Rg.Sw.AbsSt.Vac.step {j : ℕ} (hDS : DslopeFam) (hP : PJ Γ T s₀ B E cz j) (hvan : ∀ g, ehat E s₀ j s₀ g = 0)
    (hcz : Continuous cz)
    (hTlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → ∀ g, T (fun x => a * F x + F' x) g = a * T F g + T F' g)
    (hT0 : ∀ g, T (fun _ => 0) g = 0)
    (hTcont : ∀ F : ℂ → G → ℂ, ContinuousOn (fun y : ℂ × G => F y.1 y.2) (B ×ˢ univ) → (∀ g, DifferentiableOn ℂ (F · g) B) →
      ∀ g, ContinuousOn (fun z => T (F z) g) B) :
    PJ Γ T s₀ B E cz (j + 1) := by sorry
