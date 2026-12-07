-- Prove2me | Theorems.hex_f3.hex_15.Thm_PositivityTheory_Rg_Sw_Glob_FTD_ftLoc_eq
-- name    : PositivityTheory.Rg.Sw.Glob.FTD.ftLoc_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:58:25.671121+00:00
-- url     : https://prove2.me/theorems/f31564cb-c78c-5881-a854-a465a00359e1
-- title:
--   FTD: ft Loc eq
-- statement:
--   The FTD construction uses the ft Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L97-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ReTraceEq.lean#L97-L113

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

theorem PositivityTheory.Rg.Sw.Glob.FTD.ftLoc_eq (ε : Fin m → Bool) (t : ℝ) (ht : t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SchwartzMap (Fin m → Fin n → ℂ) ℂ) (u : Fin m → Fin n → ℂ),
      ftLoc ε t (⇑S) u = (c : ℂ) * 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lc (m := m) (n := n)).symm S)
        (Mt ε t ht u) := by sorry
