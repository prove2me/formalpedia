-- Prove2me | Theorems.hex_db.hex_7b.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_lvlChar_succ
-- name    : PositivityTheory.RgUd.Form.U.Lift2.TrM.lvlChar_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:49:50.349253+00:00
-- url     : https://prove2.me/theorems/db7b42a1-938b-5675-962e-d2aaa4e604c1
-- title:
--   Tr M: lvl Char succ
-- statement:
--   The Tr M construction uses the lvl Char succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L312-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/SmoothColumnLifts/FinSumFinEquivSymmEq.lean#L312-L327

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Lift2.TrM.lvlChar_succ (ψ : AddChar k Circle) (m N : ℕ) (u : GL (Fin N) k) (hu : u ∈ derUnip k N (m + 2)) :
    lvlChar k ψ N (m + 1) ⟨u, derUnip_succ_le N (m + 1) hu⟩ = lvlChar k ψ N (m + 2) ⟨u, hu⟩ := by sorry
