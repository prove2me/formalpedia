-- Prove2me | Theorems.hex_e3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_contDiff_matActC_b029b2b3b132
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_contDiff_matActC_b029b2b3b132
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:16:12.313404+00:00
-- url     : https://prove2.me/theorems/e361dd96-be5d-4c87-87db-111852787945
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice cont Diff mat Act C b029b2b3b132: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice cont Diff mat Act C b029b2b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice cont Diff mat Act C b029b2b3b132 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice cont Diff mat Act C b029b2b3b132 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L49-L51

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_contDiff_matActC_b029b2b3b132 {k : WithTop ℕ∞} (A : Matrix J J ℚ) : ContDiff ℝ k (matActC A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«contDiff_matActC» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_contDiff_matActC_b029b2b3b132
