-- Prove2me | Theorems.hex_e4.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RelDual_exists_coord__098790be507f
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_RelDual_exists_coord__098790be507f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:10.712844+00:00
-- url     : https://prove2.me/theorems/e4455ec0-1c43-5b3c-9639-0a3abdb58211
-- title:
--   P2 M Global Theory Companion Theory Ar Rel Dual exists coord  098790be507f: P2 M Global Theory Companion Theory Ar Rel Dual exists coord  098790be507f
-- statement:
--   The P2 M Global Theory Companion Theory Ar Rel Dual exists coord  098790be507f construction uses the P2 M Global Theory Companion Theory Ar Rel Dual exists coord  098790be507f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L63-L65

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_RelDual_exists_coord__098790be507f (H : Host E) {y : E} (hy : y ∈ Algebra.adjoin ℚ {(H.rt : E)}) :
    ∃ u v : ℚ, y = u + v * (H.rt : E) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«RelDual».«exists_coord'» := P2M_GlobalTheory_CompanionTheory_Ar_RelDual_exists_coord__098790be507f
