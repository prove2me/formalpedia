-- Prove2me | Theorems.hex_f0.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isWeightedHomogeneous_segreMonomial_abba731edb6c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isWeightedHomogeneous_segreMonomial_abba731edb6c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:38.917078+00:00
-- url     : https://prove2.me/theorems/f06b08b3-dcc0-59ff-9f44-72e82618f439
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Weighted Homogeneous segre Monomial abba731edb6c: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Weig
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Weighted Homogeneous segre Monomial abba731edb6c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form is Weighted Homogeneous segre Monomial abba731edb6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L111-L115

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isWeightedHomogeneous_segreMonomial_abba731edb6c (k : K) (f : (k : K) → ι k) :
    IsWeightedHomogeneous (blockW k) (∏ k', (X ⟨k', f k'⟩ : MRing ι)) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«isWeightedHomogeneous_segreMonomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_isWeightedHomogeneous_segreMonomial_abba731edb6c
