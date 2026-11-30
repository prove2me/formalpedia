-- Prove2me | Theorems.hex_df.hex_1b.Thm_AgnosticTNS_Aux_PTH_path_schedule_bounds
-- name    : AgnosticTNS.Aux.PTH.path_schedule_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:50:48.732897+00:00
-- url     : https://prove2.me/theorems/df1b96fd-6ce1-5159-9ea0-0596546dff21
-- title:
--   Path schedule as a learning sequence: $r_i\le\chi^c$, $q_i\le\kappa_c$, $a_i\le1+\kappa_c$
-- statement:
--   This is the path part of Remark 5.13: the learning-sequence bound contains the matrix-product-state schedule.
--
--   Let $G$ be a graph on $V=[n]$ with $n\ge1$, let $d\ge 2$ be the local dimension and $\chi\ge1$ the bond dimension, and let $\pi$ be a linear ordering of $V$, $v_i=\pi^{-1}(i)$, with cutwidth $c=\mathrm{cw}(\pi)=\max_i|\mathrm{cut}_G(\{v_1,\dots,v_i\})|$. Take the path schedule
--   $$
--   S_i=\{v_1,\dots,v_i\},\qquad F_i=\{v_i\},\qquad I_1=\emptyset,\quad I_i=\{i-1\}\ (i\ge2).
--   $$
--   This is a learning sequence of length $L=n$, and with the rank bounds $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$, $q_i=\lceil\log_d r_i\rceil$ and $a_i=|F_i|+\sum_{j\in I_i}q_j$ it satisfies, for every step $i$,
--   $$
--   r_i\le\chi^{c},\qquad q_i\le\kappa_c:=\max\{1,\lceil c\log_d\chi\rceil\},\qquad a_i\le 1+\kappa_c .
--   $$
--
--   Plugged into the precise bound of Theorem 4.8, these estimates give the dependence $\chi^c d^{\kappa_c+1}$ of the MPS learner in Theorem 6.16.
--
--   **Formalization Note** Positions are 0-based: step $i$ ($0\le i<n$) has $S_i=\{v:\pi(v)\le i\}$ and $F_i=\{\pi^{-1}(i)\}$, and $j\in I_i$ iff $j+1=i$. The ceiling $\lceil c\log_d\chi\rceil$ is written `Nat.clog d (χ ^ c)`, the least $q$ with $\chi^c\le d^q$ (equal to $\lceil c\log_d\chi\rceil$ for $d\ge2$, $\chi\ge1$).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.13, Eqs. (5.31)–(5.32), p.45

import Mathlib
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_00.hex_d4.Def_AgnosticTNS_Supplement_cwOrd
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.PTH

theorem path_schedule_bounds {n : ℕ} (d χ : ℕ) (hn : 0 < n) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) :
    ∃ Ls : LearningSequence n, Ls.L = n ∧
      (∀ i : Fin Ls.L, ∃ k : Fin n, k.val = i.val ∧
        Ls.S i = Finset.univ.filter (fun v => π v ≤ k) ∧ Ls.F i = {π.symm k}) ∧
      (∀ i j : Fin Ls.L, j ∈ Ls.I i ↔ j.val + 1 = i.val) ∧
      ∀ i : Fin Ls.L,
        rr G χ Ls i ≤ χ ^ cwOrd G π ∧
        Nat.clog d (rr G χ Ls i) ≤ max 1 (Nat.clog d (χ ^ cwOrd G π)) ∧
        aR d Ls (rr G χ Ls) i ≤ 1 + max 1 (Nat.clog d (χ ^ cwOrd G π)) := by sorry

end AgnosticTNS.Aux.PTH
