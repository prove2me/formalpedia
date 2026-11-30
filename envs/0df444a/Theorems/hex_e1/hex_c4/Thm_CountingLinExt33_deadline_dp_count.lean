-- Prove2me | Theorems.hex_e1.hex_c4.Thm_CountingLinExt33_deadline_dp_count
-- name    : CountingLinExt33.deadline_dp_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:19:44.235941+00:00
-- url     : https://prove2.me/theorems/e1c4dc37-df32-5d17-8713-4bc106100470
-- title:
--   §3.3 — summing the deadline DP over all compatible patterns yields $e(P)$
-- statement:
--   Let $P=(V,<_P)$ be a poset on $n$ elements, $B\subseteq V$ an antichain and $X=V\setminus B$ the core. For $v\in B$ let $D_v=\{x\in X:x<_Pv\}$ and $S_v=\{x\in X:v<_Px\}$, and let $\Lambda=\bigcup_vD_v$, $Y=\bigcup_vS_v$. A **pattern** $g$ selects $g(v)\in S_v$ for each $v\in B$ with $S_v\neq\varnothing$; it is **compatible** if $P$ together with the relations $g(v)<y$ ($y\in S_v\setminus\{g(v)\}$) is acyclic, and then $P_g$ is the transitive closure.
--
--   For each compatible pattern $g$, let $W(g)$ be the total weight of the paths of the deadline dynamic program from the initial state $(\varnothing,(A_c(\varnothing))_c)$ to the terminal state $(X,0)$. Then
--   $$\sum_{g\text{ compatible}}W(g)=e(P).$$
--
--   **Formalization Note** $W(g)$ is the weight of the $n$-step paths; by Lemma 5 no terminal path has another length.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.3, p. 5 ("By (5) and Lemma 5, summing the output of the deadline DP over all compatible patterns $g$ yields $e(P)$")

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem deadline_dp_count (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    deadlineCount P B = extensionCount P := by sorry

end CountingLinExt33
