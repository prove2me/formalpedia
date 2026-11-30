-- Prove2me | Theorems.hex_f1.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_exp_eq_pow
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.exp_eq_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:23.713225+00:00
-- url     : https://prove2.me/theorems/f1248292-9fce-50e4-a9c7-eb7462cce6aa
-- title:
--   Trace Integrality: exp eq pow
-- statement:
--   The Trace Integrality construction uses the exp eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L454-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L454-L458

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.exp_eq_pow (T d : ℕ) (hT : 0 < T) :
    Real.exp (-((d : ℤ) : ℝ) * Real.log T) = (1 / Real.sqrt T) ^ (2 * d) := by sorry
