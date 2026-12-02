-- Prove2me | Theorems.hex_e9.hex_67.Thm_GlobalTheory_T_log_det_eq_ball_potential
-- name    : GlobalTheory.T.log_det_eq_ball_potential
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T17:31:15.949289+00:00
-- url     : https://prove2.me/theorems/e967c681-3a73-573b-90f1-91c61ec9cef3
-- title:
--   T: log det eq ball potential
-- statement:
--   The T construction uses the log det eq ball potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEqBallPotentialStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetEqBallPotentialStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e8.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEqBallPotential
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_44.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEqBallPotentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_det_eq_ball_potential : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {j j' n g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ] (e : Ix Ψ j j' ≃ Fin g) (q : Ψ × Fin j × Fin j' ≃ Fin n) (t : Fin n → ℂ) (R : RiemLat E g Λ), t ∈ ballDom q → R.Hm = (1 - (bigZe e q t)ᴴ * bigZe e q t)⁻¹ → R.logDet (fun τ (i : Fin j') => (Pi.single (e (Sum.inl i, τ)) 1 : Fin g → ℂ)) = ballPot q t := by sorry
