-- Prove2me | Theorems.hex_db.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_zero_17683122a379
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_zero_17683122a379
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:21.770821+00:00
-- url     : https://prove2.me/theorems/db99b525-1c5e-536a-b7a2-fb7ccd2dcae0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List zero 17683122a379: P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List zero 17683122a379
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List zero 17683122a379 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel two Block List zero 17683122a379 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModel.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModel.lean#L43-L46

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_cd.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DoubleBlock
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_zero_17683122a379 (m m' : ConeMetric ℂ (Ix κ)) (D : ℕ) :
    twoBlockList m m' D 0 = fun _ => blockLine m' 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«twoBlockList_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockList_zero_17683122a379
