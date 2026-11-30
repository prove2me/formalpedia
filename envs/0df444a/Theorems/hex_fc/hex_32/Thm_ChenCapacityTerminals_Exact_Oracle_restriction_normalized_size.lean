-- Prove2me | Theorems.hex_fc.hex_32.Thm_ChenCapacityTerminals_Exact_Oracle_restriction_normalized_size
-- name    : ChenCapacityTerminals.Exact.Oracle.restriction_normalized_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:25:14.986682+00:00
-- url     : https://prove2.me/theorems/fc32fcd0-438b-5d90-a12e-e17eee16c638
-- title:
--   Section 4.1: total normalized mass $\le 3n$ and $s(D|_C)\le 1+a(C)$ for restrictions
-- statement:
--   This is the size accounting of Section 4.1 of the source ("Counting full-size oracle calls"), stated for the mission's networks: "Write $M=m+n$ and give each nonroot mass $a(v)=1+\lceil n\deg^-(v)/M\rceil$, with $a(r)=1$. Total mass is at most $3n$. Measure a network $H$ by $s(H)=|V(H)|+(n/M)|E(H)|$. In a restriction to $B$ the vertex count plus the scaled arc count is at most $1+a(B)$, by summing over heads in the original orientation. ... every temporary sink arc costs $n/M\le1$."
--
--   Let $G$ be a directed multigraph on $V$ with $n=|V|$ vertices and arc list $E$. Write $M=n+|E|$, and let $r$ be a root. The normalized masses are
--   $$
--   a(r)=1,\qquad a(v)=1+\left\lceil \frac{n\,\deg^-(v)}{M}\right\rceil\quad (v\ne r).
--   $$
--   Let $C$ be a vertex set with $r\notin C$. The restriction $D|_C$ has vertex set $C\cup\{r\}$; its arcs are the arcs of $G$ with head in $C$, and each tail outside $C$ is redirected to $r$. Then:
--   1. $a(V)\le 3n$;
--   2. $s(D|_C)=|C\cup\{r\}|+\dfrac nM\,|E(D|_C)|\le 1+a(C)$;
--   3. $n/M\le 1$.
--
--   These bounds replace $1+b(B)$ in the depth charge of Theorem 3.2 when every packed oracle call must have $O(n)$ vertices and $O(M)$ arcs.
--
--   **Formalization Note.** $a$ is the mission's `normalizedMass G r`, with the ceiling written as the natural-number quotient $\lfloor (n\deg^-(v)+M-1)/M\rfloor$. $s$ is `normalizedSize n M`, $M$ is `G.size`, and $a(C)$ is `mass (normalizedMass G r) C`. No validity hypothesis is needed. If $M=0$, then $V$ is empty and $n/M$ is interpreted as $0$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 'Counting full-size oracle calls', first paragraph: masses a(v), 'Total mass is at most 3n', 'In a restriction to B the vertex count plus the scaled arc count is at most 1 + a(B)', 'every temporary sink arc costs n/M <= 1'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem restriction_normalized_size (G : Network) (r : ℕ) (C : Finset ℕ) (hrC : r ∉ C) :
    -- the restriction D|C: arcs with heads in C, external tails redirected to the root r
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    let n : ℕ := G.vertices.card
    let M : ℕ := G.size
    -- total normalized mass a(V) is at most 3n ...
    (G.vertices.sum fun v => normalizedMass G r v) ≤ 3 * n ∧
    -- ... a restriction has normalized size s(D|C) ≤ 1 + a(C) ...
    normalizedSize n M R ≤ 1 + (mass (normalizedMass G r) C : ℝ) ∧
    -- ... and a temporary sink arc costs n / M ≤ 1
    (n : ℝ) / M ≤ 1 := by sorry

end ChenCapacityTerminals.Exact.Oracle
