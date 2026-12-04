-- Prove2me | Theorems.hex_e8.hex_d7.Thm_PositivityTheory_Sph_IntM_sub
-- name    : PositivityTheory.Sph.IntM.sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:06:29.926117+00:00
-- url     : https://prove2.me/theorems/e8d7d6f4-3030-5e17-bdad-024a4af4f717
-- title:
--   Int M: sub
-- statement:
--   The Int M construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/BelowIffRows.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/BelowIffRows.lean#L21-L22

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_8e.hex_34.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsVBallSubset
import Definitions.hex_2d.hex_b5.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsIsUnitAddMul
import Definitions.hex_35.hex_69.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LattEq
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k]

theorem PositivityTheory.Sph.IntM.sub {m p : Type} {Z Z' : Matrix m p k} (h : IntM Z) (h' : IntM Z') : IntM (Z - Z') := by sorry
