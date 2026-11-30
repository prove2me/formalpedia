-- Prove2me | Theorems.hex_f2.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_smul_one_3f403c3e2bb6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_smul_one_3f403c3e2bb6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:33.754208+00:00
-- url     : https://prove2.me/theorems/f2e30743-0892-5598-85e1-7059583dbb1d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act smul one 3f403c3e2bb6: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act smul one 3f403c3e2bb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act smul one 3f403c3e2bb6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice mat Act smul one 3f403c3e2bb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L35-L40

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_smul_one_3f403c3e2bb6 [DecidableEq J] (q : ℚ) (x : J → Ω) :
    matAct (q • (1 : Matrix J J ℚ)) x = fun i => (q : Ω) * x i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«matAct_smul_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matAct_smul_one_3f403c3e2bb6
