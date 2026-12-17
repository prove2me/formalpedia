-- Prove2me | Theorems.hex_ef.hex_d4.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_SparseGenus_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:29.752342+00:00
-- url     : https://prove2.me/theorems/efd41bc4-2c0a-50ae-9683-099eb51d0c62
-- title:
--   A bound on flow area rank implies sparsity of connected minors
-- statement:
--   Let $G$ be a finite four-port map. Suppose there are $k$ rational linear tests on the first coordinate of a closed planar flow such that vanishing of every test forces zero total signed area. Then every collection of $j$ blocks in any partition into connected blocks spans at most $200(j+k)$ distinct directed arcs between different blocks.
--
--   $$
--   \begin{gathered}
--   L:\mathbb Q^{D}\longrightarrow\mathbb Q^k,\qquad
--   L(u_1)=0\ \Longrightarrow\ A_{\rm tot}(u)=0,\\
--   \left|\{(a,b)\in S^2:a\ne b,\ \exists d\in D,\
--   p(d)=a,\ p(\operatorname{flip}d)=b\}\right|
--   \le 200(|S|+k).
--   \end{gathered}
--   $$
--
--   For a list $l$ of rational planar vectors, let $A(l)=\sum_{i<j}\det(l_i,l_j)$. The total area is the sum of $A$ over the cyclic lists of four vectors at the vertices. Here $D$ is the set of ports, $u_1$ is the first coordinate of the rational flow $u$, and $L$ collects the tests. A closed flow balances at each vertex and changes sign across paired ports. The partition assigns each port its vertex's block $p(d)$, and $S$ selects the blocks to count.
--
--   The result converts a linear bound on flow constraints into the combinatorial sparsity required by the separator theorem.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L107-L109 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus := by sorry
