-- Prove2me | Theorems.hex_e5.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_isInvMat_of_mul_426fbdeb7429
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_isInvMat_of_mul_426fbdeb7429
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:27.745053+00:00
-- url     : https://prove2.me/theorems/e5386cf6-1b0f-58eb-ae12-ac9df4b72352
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice is Inv Mat of mul 426fbdeb7429: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice is Inv Mat of mul 426fbdeb7429
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice is Inv Mat of mul 426fbdeb7429 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice is Inv Mat of mul 426fbdeb7429 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L72-L73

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_isInvMat_of_mul_426fbdeb7429 [DecidableEq J] {A A' : Matrix J J ℚ} (h1 : A * A' = 1) (h2 : A' * A = 1) : IsInvMat A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«isInvMat_of_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_isInvMat_of_mul_426fbdeb7429
