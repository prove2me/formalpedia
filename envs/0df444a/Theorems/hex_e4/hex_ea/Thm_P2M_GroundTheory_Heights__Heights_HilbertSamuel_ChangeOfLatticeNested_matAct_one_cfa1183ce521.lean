-- Prove2me | Theorems.hex_e4.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_matAct_one_cfa1183ce521
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_matAct_one_cfa1183ce521
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:30.560736+00:00
-- url     : https://prove2.me/theorems/e4ea9d88-0eed-556e-b8ec-306b49e43053
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested mat Act one cfa1183ce521: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested mat Act one cfa1183ce5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested mat Act one cfa1183ce521 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice Nested mat Act one cfa1183ce521 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNestedLattice.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNestedLattice.lean#L23-L28

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLatticeNested

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_matAct_one_cfa1183ce521 {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J] [DecidableEq J] (x : J → Ω) :
    matAct (1 : Matrix J J ℚ) x = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLatticeNested».«matAct_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLatticeNested_matAct_one_cfa1183ce521
