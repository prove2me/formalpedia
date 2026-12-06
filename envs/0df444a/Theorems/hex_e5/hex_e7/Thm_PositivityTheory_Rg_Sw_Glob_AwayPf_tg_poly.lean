-- Prove2me | Theorems.hex_e5.hex_e7.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_tg_poly
-- name    : PositivityTheory.Rg.Sw.Glob.AwayPf.tg_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:10.054025+00:00
-- url     : https://prove2.me/theorems/e5e7ce05-41c2-54b7-ab94-ba0a80fe2af0
-- title:
--   Away Pf: tg poly
-- statement:
--   The Away Pf construction uses the tg poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayInB.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/AwayInB.lean#L65-L67

import Definitions.hex_06.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInA
import Definitions.hex_b0.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate SchwartzMap
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AwayPf
variable {T : Type} [Fintype T] [DecidableEq T] {m n : ℕ} (τ : T)

theorem PositivityTheory.Rg.Sw.Glob.AwayPf.tg_poly (p : MvPolynomial (T × Fin m × Fin n × Bool) ℂ) :
    (fun b : Bsp τ m n => MvPolynomial.eval (fun k => vC τ k b) p).HasTemperateGrowth := by sorry
