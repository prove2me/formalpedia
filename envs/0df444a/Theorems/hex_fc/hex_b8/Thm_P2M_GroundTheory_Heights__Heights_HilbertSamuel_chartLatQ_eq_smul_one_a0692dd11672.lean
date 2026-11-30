-- Prove2me | Theorems.hex_fc.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLatQ_eq_smul_one_a0692dd11672
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLatQ_eq_smul_one_a0692dd11672
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:23:26.932765+00:00
-- url     : https://prove2.me/theorems/fcb8d843-debf-58e2-828c-387df472e573
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat Q eq smul one a0692dd11672: P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat Q eq smul one a0692dd11672
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat Q eq smul one a0692dd11672 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat Q eq smul one a0692dd11672 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefSectionsAsymptotic.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefSectionsAsymptotic.lean#L20-L24

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_d4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionGrowth
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionsAsymptotic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLatQ_eq_smul_one_a0692dd11672 (y : (Σ k, ι k) → Ω) (a : K → ℤ) (τ : ℕ) :
    chartLatQ y a τ = chartLatQ y ((τ : ℤ) • a) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«chartLatQ_eq_smul_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLatQ_eq_smul_one_a0692dd11672
