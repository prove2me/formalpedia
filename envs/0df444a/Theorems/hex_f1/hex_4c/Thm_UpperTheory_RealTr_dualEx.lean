-- Prove2me | Theorems.hex_f1.hex_4c.Thm_UpperTheory_RealTr_dualEx
-- name    : UpperTheory.RealTr.dualEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:18:16.670079+00:00
-- url     : https://prove2.me/theorems/f14c09fc-bfb3-501d-a2e2-68abbcdfe55d
-- title:
--   Real Tr: dual Ex
-- statement:
--   The Real Tr construction uses the dual Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/DualEx.lean#L86-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/DualEx.lean#L86-L132

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_d3.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_DualEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)

theorem UpperTheory.RealTr.dualEx :
    ∀ (n : ℕ) (E : KMod n) (T : E.V →L[ℂ] E.V), (∀ k, T * E.ρ k = E.ρ k * T) → ∃ (E' : KMod n) (e : (E.V →L[ℂ] ℂ) ≃ₗ[ℂ] E'.V) (T' : Module.End ℂ E'.V),
      (∀ k ξ, e (ξ ∘L E.ρ k⁻¹) = E'.ρ k (e ξ)) ∧ (∀ ξ, e (dualT E T ξ) = T' (e ξ)) ∧
      ∀ k, LinearMap.trace ℂ E'.V (E'.ρ k : E'.V →ₗ[ℂ] E'.V) = LinearMap.trace ℂ E.V (E.ρ k⁻¹ : E.V →ₗ[ℂ] E.V) ∧
        LinearMap.trace ℂ E'.V ((E'.ρ k : E'.V →ₗ[ℂ] E'.V) * T') = LinearMap.trace ℂ E.V ((E.ρ k⁻¹ * T : E.V →L[ℂ] E.V) : E.V →ₗ[ℂ] E.V) := by sorry
