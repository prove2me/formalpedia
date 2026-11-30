-- Prove2me | Theorems.hex_f8.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_twist_prod
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.twist_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:51:22.07894+00:00
-- url     : https://prove2.me/theorems/f8273846-00e2-53e8-8413-d9ca836608a8
-- title:
--   Frame At: twist prod
-- statement:
--   The Frame At construction uses the twist prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L292-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L292-L365

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.twist_prod (F : FrameD n J₀ Ω p q) (r : Ψ × Fin (p + q)) :
    ∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k' =
      chartX x₀ F ^ wtOf m r * (if h : 0 < p ∧ p ≤ (r.2 : ℕ) + 1 then (zW A x₀ F r.1 h.1)⁻¹ else 1) *
        (if h : 0 < q ∧ (r.2 : ℕ) + 1 = p + q then (zO A x₀ F r.1 h.1)⁻¹ else 1) := by sorry
