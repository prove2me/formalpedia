-- Prove2me | Theorems.hex_ed.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fock_adjoint_bound
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_adjoint_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:25:59.452687+00:00
-- url     : https://prove2.me/theorems/edf3aa89-3df2-5a74-90b6-fcde049cdd89
-- title:
--   Trace Integrality: fock adjoint bound
-- statement:
--   The Trace Integrality construction uses the fock adjoint bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockSelfImEqZero.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockSelfImEqZero.lean#L130-L140

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_adjoint_bound {κ ι : Type} (p : MvPolynomial κ ℂ) (Y J : MvPolynomial ι ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h1 : fockF p p = fockF Y J) (h2 : (fockF J J).re ≤ K * (fockF p p).re) :
    (fockF p p).re ≤ K * (fockF Y Y).re := by sorry
