-- Prove2me | Theorems.hex_fa.hex_f3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiableOn_eval__fa1824d5b005
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiableOn_eval__fa1824d5b005
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:14.297544+00:00
-- url     : https://prove2.me/theorems/faf3be46-a5d1-5482-b57f-0cc278156110
-- title:
--   P2 M Global Theory Companion Theory Ar Std Smooth Chart differentiable On eval  fa1824d5b005: P2 M Global Theory Companion Theory Ar Std Smooth Chart differentiable On eval  fa1824d5b005
-- statement:
--   The P2 M Global Theory Companion Theory Ar Std Smooth Chart differentiable On eval  fa1824d5b005 construction uses the P2 M Global Theory Companion Theory Ar Std Smooth Chart differentiable On eval  fa1824d5b005 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerivationDeterminesChart.lean#L16-L30

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R ι : Type} [CommRing R]

theorem P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiableOn_eval__fa1824d5b005 [Fintype ι] {n : ℕ} {B : Set (Fin n → ℂ)}
    (ψ : (Fin n → ℂ) → (R →+* ℂ)) (hψ : ∀ r : R, DifferentiableOn ℂ (fun b => ψ b r) B)
    (p : MvPolynomial ι R) :
    DifferentiableOn ℂ (fun bx : (Fin n → ℂ) × (ι → ℂ) => eval₂ (ψ bx.1) bx.2 p)
      (B ×ˢ Set.univ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«StdSmoothChart».«differentiableOn_eval₂» := P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiableOn_eval__fa1824d5b005
