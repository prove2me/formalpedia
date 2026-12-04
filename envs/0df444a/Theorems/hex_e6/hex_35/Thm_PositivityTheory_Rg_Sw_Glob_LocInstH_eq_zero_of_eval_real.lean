-- Prove2me | Theorems.hex_e6.hex_35.Thm_PositivityTheory_Rg_Sw_Glob_LocInstH_eq_zero_of_eval_real
-- name    : PositivityTheory.Rg.Sw.Glob.LocInstH.eq_zero_of_eval_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:10:46.317074+00:00
-- url     : https://prove2.me/theorems/e635d5cd-6ea5-567e-8dec-e4be53900e61
-- title:
--   Loc Inst H: eq zero of eval real
-- statement:
--   The Loc Inst H construction uses the eq zero of eval real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocInstA.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocInstA.lean#L41-L60

import Definitions.hex_d2.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstSt
import Definitions.hex_4e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocInstH
variable {σ : Type}

theorem PositivityTheory.Rg.Sw.Glob.LocInstH.eq_zero_of_eval_real (p : MvPolynomial σ ℂ) (h : ∀ y : σ → ℝ, eval (fun i => (y i : ℂ)) p = 0) : p = 0 := by sorry
