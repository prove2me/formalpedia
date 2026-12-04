-- Prove2me | Theorems.hex_ea.hex_af.Thm_PositivityTheory_Sph_M2_Chart_exists_compl
-- name    : PositivityTheory.Sph.M2.Chart.exists_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:07.859638+00:00
-- url     : https://prove2.me/theorems/eaaf2bc1-c4b3-56f3-93d4-8d97feb31142
-- title:
--   Chart: exists compl
-- statement:
--   The Chart construction uses the exists compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L18-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemIntGLIff.lean#L18-L50

import Definitions.hex_1e.hex_70.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocModSt
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.Chart
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal PositivityTheory.ThKH.Iwas
variable {L : Type} [Field L] {c : L →+* L} {β : Type} [Fintype β] [DecidableEq β]

theorem PositivityTheory.Sph.M2.Chart.exists_compl (hc : ∀ x, c (c x) = x) {w : L} (hw : w + c w = 1) {Y : Matrix (β ⊕ β) β L} {R : Matrix β (β ⊕ β) L}
    (hR : R * Y = 1) (hY : Yᵀ * Wm L β * Y.map c = 0) : ∃ X : Matrix (β ⊕ β) β L, Iso c (Wm L β) (Wm L β) (fromCols Y X) := by sorry
