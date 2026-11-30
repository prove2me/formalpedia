-- Prove2me | Theorems.hex_dc.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lt_nonneg
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lt_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:34.100502+00:00
-- url     : https://prove2.me/theorems/dc4c341f-413b-5f7b-8ad3-953602a7ac4c
-- title:
--   Trace Integrality: lt nonneg
-- statement:
--   The Trace Integrality construction uses the lt nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L28-L30

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lt_nonneg {n : ℕ} (lt : DomWeight (n + 1)) (h0 : lt.w (Fin.last n) = 0) (i : Fin (n + 1)) : 0 ≤ lt.w i := by sorry
