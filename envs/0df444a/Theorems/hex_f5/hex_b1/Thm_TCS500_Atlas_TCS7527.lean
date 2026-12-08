-- Prove2me | Theorems.hex_f5.hex_b1.Thm_TCS500_Atlas_TCS7527
-- name    : TCS500.Atlas.TCS7527
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.620486+00:00
-- url     : https://prove2.me/theorems/f5b1e2f8-a0e1-5af1-81a3-a1dc3f9b2c64
-- title:
--   Polylogarithmic communication for two-server private information retrieval (TCS-7527)
-- statement:
--   Private information retrieval lets a user recover a selected database bit without revealing its index to either server. Do there exist a real constant $C>0$ and an integer $k\ge1$ such that, for every integer $n\ge2$, a classical one-round two-server protocol with perfect correctness and perfect privacy has total communication at most
--
--
--   $$
--
--   C(\log_2 n)^k
--
--   $$
--
--
--   bits for every database $x\in\{0,1\}^n$, requested index $i\in[n]$, and outcome of the user's randomness? The two servers each hold the entire database and do not communicate or collude. Model & notation specifies the protocol and exact privacy requirement. There is no computational hardness assumption or bound on local computation.
--
--   Write $[n]=\{1,\ldots,n\}$. For each $n$, a protocol specifies a nonempty finite randomness set $\mathcal R_n$, query maps $Q_{1,n},Q_{2,n}$, deterministic answer maps $A_{1,n},A_{2,n}$, and a deterministic recovery map $D_n$. Queries and answers are finite binary strings. The user samples $r$ uniformly from $\mathcal R_n$, independently of the database, and sends $q_j=Q_{j,n}(i,r)$ to server $j$. The server sends back $a_j=A_{j,n}(x,q_j)$. There is one query and one answer per server. The user starts with only $n,i,r$, with no database-dependent advice or shared secret.
--
--   Perfect correctness means $D_n(i,r,a_1,a_2)=x_i$ for every $x,i,r$. Perfect privacy means that for each $j\in\{1,2\}$ and all $i,i'\in[n]$, the random strings $Q_{j,n}(i,r)$ and $Q_{j,n}(i',r)$ have identical distributions. Since answers are deterministic functions of a server's database and query, this also protects its entire view. The servers follow the protocol; robustness to false answers and confidentiality of the rest of the database from the user are not required.
--
--   The cost is the maximum of $|q_1|+|q_2|+|a_1|+|a_2|$ over all $x,i,r$, where $|w|$ is the bit length of a string $w$. Protocol descriptions may depend on $n$ but not on $x$ or $i$. There is no uniformity or local-running-time restriction. The same constants $C,k$ must work for every database size; they cannot grow with $n$. Answers may contain more than one bit.
--
--   Give a complete Lean-checked proof that such a protocol family and universal constants exist, or prove the logical negation. Privacy must be exact against each computationally unbounded individual server. The bound includes both queries and both answers in the worst case. Computational privacy, database-dependent client preprocessing, or a growing number of servers changes the target.
-- source:
--   TCS-7527, Polylogarithmic communication for two-server private information retrieval, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7527. Zeev Dvir; Sivakanth Gopi 2-Server PIR with sub-polynomial communication, Definition 1.1 and Theorem 1, printed pp. 2–3; one-round, perfect correctness and privacy, worst-case total bits. https://arxiv.org/abs/1407.6692. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Combinatorics.lean (Atlas500.B.tcs7527).

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS7527 :
    Atlas500.B.tcs7527 := by sorry
