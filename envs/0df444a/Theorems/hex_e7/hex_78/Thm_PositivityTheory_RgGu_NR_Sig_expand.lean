-- Prove2me | Theorems.hex_e7.hex_78.Thm_PositivityTheory_RgGu_NR_Sig_expand
-- name    : PositivityTheory.RgGu.NR.Sig.expand
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:32:38.004393+00:00
-- url     : https://prove2.me/theorems/e77871ed-362c-5c93-b24c-42dbeeb23bf6
-- title:
--   Sig: expand
-- statement:
--   The Sig construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/PosMkIff.lean#L54-L59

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
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem PositivityTheory.RgGu.NR.Sig.expand (B : Sq W) (v w : W) : B v w = qf (gram B) (ef W v) (ef W w) := by sorry
