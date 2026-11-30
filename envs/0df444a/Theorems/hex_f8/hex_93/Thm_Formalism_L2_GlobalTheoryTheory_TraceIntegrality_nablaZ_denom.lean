-- Prove2me | Theorems.hex_f8.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nablaZ_denom
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nablaZ_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:31:54.976188+00:00
-- url     : https://prove2.me/theorems/f893ef7c-2c2e-4da1-a805-684859f68d45
-- title:
--   Trace Integrality: nabla Z denom
-- statement:
--   The Trace Integrality construction uses the nabla Z denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/MapIntRatComplex.lean#L60-L71

import Definitions.hex_7d.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ApplyWordMemDualGen
import Definitions.hex_09.hex_bc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowAct
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nablaZ_denom {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) (q : MvPolynomial (Fin r × Fin n) ℤ)
    (hq : q ∈ dualWeyl ℤ r n ν) : ∃ N : ℤ, N ≠ 0 ∧ N • q ∈ weyl ℤ r n hn ν := by sorry
