-- Prove2me | Theorems.hex_fd.hex_04.Thm_RamanujanLiftTower136_Tower_adjacency_hecke_equation
-- name    : RamanujanLiftTower136.Tower.adjacency_hecke_equation
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T07:57:52.950131+00:00
-- url     : https://prove2.me/theorems/fd0493f4-bee7-5781-aa83-8c73bb5b8c56
-- title:
--   Adjacency equals the Hecke operator $T_P$ on functions of ideal classes
-- statement:
--   Let $p\equiv1\pmod{17}$ be prime and $n\ge1$. Let $t\mapsto[I_t]$ be the named map from vertices $t\in\mathbb Z/2^n$ to ideal classes of the level-$n$ Eichler order $E_n$, given by the coordinate ideals of (3.13). Let $A_{n,p}$ be the adjacency operator of the constructed graph, whose $j$-th neighbor rule is $f_j$. For every function $h$ on ideal classes and every vertex $t$,
--
--   $$A_{n,p}(h\circ[I_\cdot])(t)=(T_Ph)([I_t]),$$
--
--   where $(T_Ph)([I])=\sum_J h([J])$ is the sum over the prime neighbors $J$ of the representative $I$: locally principal $J\subseteq I$, equal to $I$ away from $P$, with $\operatorname{nrd}(J)=P\operatorname{nrd}(I)$. Each $J$ is counted once, even when classes coincide.
--
--   This is the operator identity of Proposition 4.2, identifying each edge label with a Hecke neighbor.
--
--   **Formalization Note** This is the third conjunct of `adjacency_is_hecke`, stated separately. The Hecke sum is a finite-support `finsum` over the neighbors of the chosen representative `Quot.out` of the class.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), p.17 (PDF p.18), Proposition 4.2 and its proof (local neighbor double coset U diag(π,1)U = ⊔_{j=1}^{p+1} (x_j)_P U). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals
import Definitions.hex_00.hex_90.Def_RamanujanLiftTower136_Tower_Graphs

namespace RamanujanLiftTower136.Tower
theorem adjacency_hecke_equation (p n : ℕ) (hp : admissible p) (hn : 1 ≤ n)
    (h : IdealClass → ℂ) (t : Vertex n) :
    adjacency p n (fun s => h (vertexClass n s)) t = hecke p (levelOrder n) h (vertexClass n t) := by sorry
end RamanujanLiftTower136.Tower
