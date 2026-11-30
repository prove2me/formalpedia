-- Prove2me | Theorems.hex_f9.hex_33.Thm_Formalism_BranchingDeterminantCap_bmK_lead_eigen
-- name    : Formalism.BranchingDeterminantCap.bmK_lead_eigen
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:24:46.431722+00:00
-- url     : https://prove2.me/theorems/f933b7e1-0066-477e-8051-42e6572a02bc
-- title:
--   Branching Determinant Cap: bm K lead eigen
-- statement:
--   The Branching Determinant Cap construction uses the bm K lead eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L2512-L2535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L2512-L2535

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap

theorem Formalism.BranchingDeterminantCap.bmK_lead_eigen {R : Type} [CommRing R] [IsDomain R] [CharZero R] {n : ℕ} (lam sg : Fin n → ℕ)
    (hIL : bmIL lam sg) (u : ℤ) :
    bmCap R n u (zmon R n (fun s => lam s - sg s) * emb R n (hw R le_rfl sg)) =
      ((bmChi lam (fun s => ((lam s - sg s : ℕ) : ℤ)) u : ℤ) : R) •
        (zmon R n (fun s => lam s - sg s) * emb R n (hw R le_rfl sg)) := by sorry
