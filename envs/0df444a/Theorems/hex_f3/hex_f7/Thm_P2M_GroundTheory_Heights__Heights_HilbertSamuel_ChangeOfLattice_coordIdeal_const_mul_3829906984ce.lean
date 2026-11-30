-- Prove2me | Theorems.hex_f3.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_coordIdeal_const_mul_3829906984ce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_coordIdeal_const_mul_3829906984ce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:35.74435+00:00
-- url     : https://prove2.me/theorems/f3f7af64-db5c-5eb2-a112-6500cee0bb09
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice coord Ideal const mul 3829906984ce: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice coord Ideal const mul 3829
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice coord Ideal const mul 3829906984ce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice coord Ideal const mul 3829906984ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L170-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L170-L191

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_coordIdeal_const_mul_3829906984ce {c : Ω} (hc : c ≠ 0) (x : J → Ω) :
    coordIdeal ℤ (fun i => c * x i) = coordIdeal ℤ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«coordIdeal_const_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_coordIdeal_const_mul_3829906984ce
