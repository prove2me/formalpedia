-- Prove2me | Theorems.hex_f0.hex_05.Thm_Formalism_GradedWeylDivisibility_LFocks_subAdj
-- name    : Formalism.GradedWeylDivisibility.LFocks_subAdj
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:00:34.939576+00:00
-- url     : https://prove2.me/theorems/f0056354-f106-4377-941a-c5898495ae2d
-- title:
--   Graded Weyl Divisibility: LFocks sub Adj
-- statement:
--   The Graded Weyl Divisibility construction uses the LFocks sub Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/FockSubAdj.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FockSpaceTableaux/FockSubAdj.lean#L10-L25

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_4c.hex_94.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockSubAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.REAL
noncomputable section
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.LFocks_subAdj {σ : Type*} [Fintype σ] [DecidableEq σ] (U : Matrix σ σ ℂ)
    (f g : MvPolynomial σ ℂ) :
    fockF (sub U f) g = fockF f (sub U.conjTranspose g) := by sorry
