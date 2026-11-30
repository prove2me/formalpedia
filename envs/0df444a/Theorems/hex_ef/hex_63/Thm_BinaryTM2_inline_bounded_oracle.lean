-- Prove2me | Theorems.hex_ef.hex_63.Thm_BinaryTM2_inline_bounded_oracle
-- name    : BinaryTM2.inline_bounded_oracle
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:57:10.213799+00:00
-- url     : https://prove2.me/theorems/ef630639-643a-4610-ae5e-abd23785cb7f
-- title:
--   Inlining a bounded Boolean oracle in an ordinary multistack Turing machine
-- statement:
--   Fix a Boolean oracle TM2 $A$ and an ordinary Boolean TM2 $S$. A single ordinary TM2 simulates every $t$-step run of $A$ whose queries have length at most $Q$, provided $S$ computes the oracle on every word of length at most $Q$ within $N$ steps. The simulation costs at most $a(t+1)(N+Q+1)$ steps for a constant independent of the input, oracle and bounds. No separate bound on the answer length is needed.
-- source:
--   Boolean counterpart of IntConeFPT.oracle_substitution (Prove2Me theorem 88563dbb-cef1-5a5c-8f96-3648c7bd5164), with an intrinsic bound for the ordinary machine's output length. Used in implementing oracle reductions for high-multiplicity bin packing.

import Mathlib
import Definitions.hex_45.hex_18.Def_HMBinPacking_OracleMachine
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace BinaryTM2

theorem inline_bounded_oracle (A : HMBinPacking.OracleMachine) (S : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (a : ℕ), ∀ (O : List Bool → List Bool)
      (x y : List Bool) (t Q N : ℕ), HMBinPacking.ORunsWithin A O x y t Q →
      (∀ q : List Bool, q.length ≤ Q → HMBinPacking.OutputsWithin S q (O q) N) →
      HMBinPacking.OutputsWithin M x y (a * (t + 1) * (N + Q + 1)) := by sorry

end BinaryTM2
