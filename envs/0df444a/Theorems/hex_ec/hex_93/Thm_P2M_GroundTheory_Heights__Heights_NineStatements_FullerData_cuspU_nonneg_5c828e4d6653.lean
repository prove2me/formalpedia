-- Prove2me | Theorems.hex_ec.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_cuspU_nonneg_5c828e4d6653
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_cuspU_nonneg_5c828e4d6653
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:42:53.622277+00:00
-- url     : https://prove2.me/theorems/ec93f113-d0da-444c-b47f-83df21c3bf9b
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Fuller Data cusp U nonneg 5c828e4d6653: P2 M Ground Theory Heights  Heights Nine Statements Fuller Data cusp U nonneg 5c828e4d6653
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Fuller Data cusp U nonneg 5c828e4d6653 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Fuller Data cusp U nonneg 5c828e4d6653 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L91-L92

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_cuspU_nonneg_5c828e4d6653 (D : FullerData II Ψ K ι Ω E Em) (z : (Σ k, ι k) → ℂ) : 0 ≤ D.cuspU z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«FullerData».«cuspU_nonneg» := P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_cuspU_nonneg_5c828e4d6653
