-- Prove2me | Theorems.hex_ea.hex_45.Thm_GlobalTheory_T_fundamental_domain_riemann_form
-- name    : GlobalTheory.T.fundamental_domain_riemann_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:19:58.224132+00:00
-- url     : https://prove2.me/theorems/ea451ddd-f93b-5562-9bca-2eda2a758a60
-- title:
--   T: fundamental domain riemann form
-- statement:
--   The T construction uses the fundamental domain riemann form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannFormStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannFormStatement.lean#L15-L16

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_fe.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fundamental_domain_riemann_form : ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ), DiscreteTopology Λ → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ k : ℤ, (l ⬝ᵥ Hm.mulVec (star l')).im = k) → (∀ w : Fin g → ℂ, (∀ l ∈ Λ, ∃ k : ℤ, (w ⬝ᵥ Hm.mulVec (star l)).im = k) → w ∈ Λ) → ∀ Fd : Set (Fin g → ℂ), IsAddFundamentalDomain Λ Fd volume → (volume Fd).toReal * ‖Hm.det‖ = 1 := by sorry
