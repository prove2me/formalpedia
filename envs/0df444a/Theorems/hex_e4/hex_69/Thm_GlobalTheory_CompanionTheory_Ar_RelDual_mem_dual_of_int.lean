-- Prove2me | Theorems.hex_e4.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_RelDual_mem_dual_of_int
-- name    : GlobalTheory.CompanionTheory.Ar.RelDual.mem_dual_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:41:54.413489+00:00
-- url     : https://prove2.me/theorems/e4692166-80d9-5db0-ab61-a6bb1c0ffb79
-- title:
--   Rel Dual: mem dual of int
-- statement:
--   The Rel Dual construction uses the mem dual of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L374-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L374-L395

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

theorem GlobalTheory.CompanionTheory.Ar.RelDual.mem_dual_of_int {c : E}
    (hc : ∀ x ∈ differentIdeal ℤ (𝓞 E), ∃ r : 𝓞 E, (r : E) = c * x) (a : 𝓞 E) :
    ∃ z : ℤ, Algebra.trace ℚ E (c * a) = z := by sorry
