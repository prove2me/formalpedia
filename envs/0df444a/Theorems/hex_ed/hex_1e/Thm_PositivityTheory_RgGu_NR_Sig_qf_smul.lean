-- Prove2me | Theorems.hex_ed.hex_1e.Thm_PositivityTheory_RgGu_NR_Sig_qf_smul
-- name    : PositivityTheory.RgGu.NR.Sig.qf_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:36:39.458628+00:00
-- url     : https://prove2.me/theorems/ed1e1941-254f-57c7-9b2a-8d55103304d4
-- title:
--   Sig: qf smul
-- statement:
--   The Sig construction uses the qf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L19-L22

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.Sig

theorem PositivityTheory.RgGu.NR.Sig.qf_smul {n : ℕ} (M : Fin n → Fin n → ℂ) (a : ℂ) (x y : Fin n → ℂ) :
    qf M (a • x) (a • y) = a * star a * qf M x y := by sorry
