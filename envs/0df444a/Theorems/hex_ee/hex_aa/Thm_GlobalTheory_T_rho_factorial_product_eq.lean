-- Prove2me | Theorems.hex_ee.hex_aa.Thm_GlobalTheory_T_rho_factorial_product_eq
-- name    : GlobalTheory.T.rho_factorial_product_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:25:18.327178+00:00
-- url     : https://prove2.me/theorems/eeaa1ed8-7aef-51b0-93f4-f16553a6de66
-- title:
--   T: rho factorial product eq
-- statement:
--   The T construction uses the rho factorial product eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoFactorialProductEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoFactorialProductEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fa.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEq
import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_1f.hex_64.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rho_factorial_product_eq : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), ∏ p, (((rhoM Ψ N) p).factorial : ℝ) = ∏ _τ : Ψ, ∏ i : Fin N, ∏ k : Fin N, (if i < k then ((k : ℝ) - (i : ℝ)) else 1) := by sorry
