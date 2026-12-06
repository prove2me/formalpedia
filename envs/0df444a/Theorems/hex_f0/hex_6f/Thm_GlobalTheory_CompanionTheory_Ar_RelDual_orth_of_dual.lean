-- Prove2me | Theorems.hex_f0.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_RelDual_orth_of_dual
-- name    : GlobalTheory.CompanionTheory.Ar.RelDual.orth_of_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:33.956004+00:00
-- url     : https://prove2.me/theorems/f06f2418-b13f-5d94-a538-671c6b75533e
-- title:
--   Rel Dual: orth of dual
-- statement:
--   The Rel Dual construction uses the orth of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L426-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L426-L460

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_7d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealPadicGeneratorLogNormStatement
import Definitions.hex_c5.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCoordinate
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RelDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.Ar.RelDual.orth_of_dual (H : Host E) {f : ℕ} (B : Module.Basis (Fin f) (Kf H) E) (K : Type) [Field K]
    (σ σ' : E →+* K) (h : σ (H.rt : E) = σ' (H.rt : E)) :
    (σ = σ' → ∑ k, σ (B.traceDual k) * σ' (B k) = 1) ∧
      (σ ≠ σ' → ∑ k, σ (B.traceDual k) * σ' (B k) = 0) := by sorry
