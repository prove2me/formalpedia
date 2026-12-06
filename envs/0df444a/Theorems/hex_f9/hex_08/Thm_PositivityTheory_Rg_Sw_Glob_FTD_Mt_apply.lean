-- Prove2me | Theorems.hex_f9.hex_08.Thm_PositivityTheory_Rg_Sw_Glob_FTD_Mt_apply
-- name    : PositivityTheory.Rg.Sw.Glob.FTD.Mt_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:33:28.500509+00:00
-- url     : https://prove2.me/theorems/f9082ba2-9f76-55a1-b291-e0dd3de2752d
-- title:
--   FTD: Mt apply
-- statement:
--   The FTD construction uses the Mt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L66-L67

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.FTD.Mt_apply (ε : Fin m → Bool) (t : ℝ) (ht : t ≠ 0) (u : Fin m → Fin n → ℂ) :
    Mt ε t ht u = (-t / Real.pi) • Lc (Dlin ε u) := by sorry
