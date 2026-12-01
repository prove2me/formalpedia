-- Prove2me | Theorems.hex_ef.hex_11.Thm_CountingLinExt33_lemma_6
-- name    : CountingLinExt33.lemma_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:23:27.785156+00:00
-- url     : https://prove2.me/theorems/ef1180e8-25b1-5ed8-bd1f-74141b2b38d6
-- title:
--   Lemma 6 — the partition $B,R,C$ and the map $f$ in polynomial time
-- statement:
--   In polynomial time, the vertex set of any undirected simple graph $G=(V,E)$ can be partitioned into $B,R,C$ such that:
--
--   1. $B$ is an independent set, $R=N_G(B)$, and $|B|\ge 5|R|$;
--   2. there is a map $f:C\to C$ such that $vf(v)\in E$ and $f(v)\neq v$ for all $v\in C$, and $|f^{-1}(u)|\le 5$ for all $u\in C$.
--
--   **Formalization Note** One program and constants $c,d$: on the encoding of any graph on $n$ vertices it runs within $c(n+1)^d$ and returns the indicator lists of $B$, $R$, $C$ followed by the list $f(0),\dots,f(n-1)$, for some flow decomposition $(B,R,C,f)$ of $G$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 6, p. 7

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

namespace CountingLinExt33

theorem lemma_6 :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        RunsWithin prog (encodeGraph G) (polyBound c d n)
          (fun mem => ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n),
            IsFlowDecomposition G B R C f ∧
            OutputIs mem (indicator B ++ indicator R ++ indicator C ++
              tabulate (fun v => (f v : ℕ)))) := by sorry

end CountingLinExt33
