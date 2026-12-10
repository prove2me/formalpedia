-- Prove2me | Theorems.hex_f5.hex_c7.Thm_Cycbp_proc_le_proc
-- name    : Cycbp.proc_le_proc
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T22:59:59.160366+00:00
-- url     : https://prove2.me/theorems/f5c775f4-65c6-5970-8f0e-7c8738fbd5d5
-- title:
--   Monotonicity of the $C_k$-process (Lemma 2.1)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k$ be a natural number and let $G$ and $H$ be graphs on the same vertex set, finite or infinite, with $E(G) \subseteq E(H)$. Then $E(G_i) \subseteq E(H_i)$ for every $i \ge 0$. The paper's lemma lets the smaller graph live on a subset of the vertices; here both graphs have the same vertex set. The paper assumes that $k \ge 5$ is odd and that graphs are finite; this statement assumes neither (for $k \le 2$ no pair is ever added, so $G_i = G$).
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 2 (Preliminaries), Lemma 2.1 (Mono).

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem proc_le_proc {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) (i : ℕ) : proc k G i ≤ proc k H i := by sorry

end Mono

end Cycbp
