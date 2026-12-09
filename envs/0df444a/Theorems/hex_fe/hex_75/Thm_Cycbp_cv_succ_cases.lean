-- Prove2me | Theorems.hex_fe.hex_75.Thm_Cycbp_cv_succ_cases
-- name    : Cycbp.cv_succ_cases
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:10:01.443382+00:00
-- url     : https://prove2.me/theorems/fe753dda-92cf-5634-9770-d24450155839
-- title:
--   Consecutive residues modulo $k$: increment or wrap around
-- statement:
--   Let $k\ge 1$. For an integer $x$ write $\bar x\in\{0,1,\dots,k-1\}$ for the residue of $x$ modulo $k$ (`Cycbp.cv`). Then for every integer $x$, either
--
--   $$
--   \overline{x+1}=\bar x+1,
--   $$
--
--   or $\bar x=k-1$ and $\overline{x+1}=0$.
--
--   This elementary fact is used to translate between a $k$-cycle given by a path on $k$ vertices plus a closing edge and the description of a cycle with integer indices read modulo $k$. It is a support lemma for the structure result on the final graph of a connected graph containing a $k$-cycle, in the Lean proof of the even-$k$ upper bound of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

universe u

theorem cv_succ_cases {k : ℕ} (hk : 0 < k) (x : ℤ) :
    (cv hk (x + 1)).val = (cv hk x).val + 1 ∨ ((cv hk x).val = k - 1 ∧ (cv hk (x + 1)).val = 0) := by sorry

end Cycbp
