-- Prove2me | Theorems.hex_f9.hex_9b.Thm_LinearSAT_linear_time_transfer
-- name    : LinearSAT.linear_time_transfer
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:26:40.227805+00:00
-- url     : https://prove2.me/theorems/f99b4ef7-b7f5-5a91-b767-053b2c8e5258
-- title:
--   Admissibility transfers along constant-factor simulations
-- statement:
--   Let $A$ and $B$ be arbitrary models and let $B$ be admissible. Suppose every program $p$ of $A$ has a stable clock $F_p$ and a program $q$ of $B$ with clock $G_q$ such that for some integer $k\ge1$ and every $x,t,b$,
--
--   $$
--   \begin{aligned}
--   F_p(x,t)\downarrow b &\Longrightarrow G_q(x,kt)\downarrow b,\\
--   G_q(x,t)\downarrow b &\Longrightarrow\exists u,\ F_p(x,u)\downarrow b .
--   \end{aligned}
--   $$
--
--   Then $A$ is admissible. Here stability means that budget zero gives no answer and all larger budgets preserve an answer once given. Both $q$ and $k$ may depend on $p$. Neither can depend on the input or the budget. No time bound in the reverse direction is assumed.
-- source:
--   Research target 7. Mission definition LinearSAT.Models, §Mathematical setting. The simulation criterion and the bounded local updates are conventions of this mission. For historical context on cost models see S. A. Cook and R. A. Reckhow, Time bounded random access machines, JCSS 7 (1973), 354–375. https://doi.org/10.1016/S0022-0000(73)80029-7

import Definitions.hex_16.hex_1d.Def_LinearSAT_Models

open LinearSAT.Models

theorem LinearSAT.linear_time_transfer (A B : Model) (hB : Admissible B)
    (h : ∀ p : A.Code, Stable (A.run p) ∧ ∃ q : B.Code, Simulates (A.run p) (B.run q)) :
    Admissible A := by sorry
