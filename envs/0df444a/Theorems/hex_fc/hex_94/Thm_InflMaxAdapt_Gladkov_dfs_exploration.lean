-- Prove2me | Theorems.hex_fc.hex_94.Thm_InflMaxAdapt_Gladkov_dfs_exploration
-- name    : InflMaxAdapt.Gladkov.dfs_exploration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:57.895606+00:00
-- url     : https://prove2.me/theorems/fc94f399-b6d5-5e14-94d6-1777eda673aa
-- title:
--   Depth-first exploration from a stopped at b or c
-- statement:
--   Let $V$ be finite and $a,b,c\in V$ pairwise distinct; configurations are sets $C$ of open edges (unordered pairs). There is an exploration of $C$ that queries one pair at a time ($S_t(C)$ the first $t$ queried pairs, the next query depending only on the answers so far), a number $N$ of steps, and events $R_b,R_c$ depending only on the states of the pairs in $S_N(C)$, such that:
--
--   1. $R_b$ and $R_c$ are disjoint, $R_b\subseteq\{a\leftrightarrow b\}$, $R_c\subseteq\{a\leftrightarrow c\}$ and $\{a\leftrightarrow b\}\subseteq R_b\cup R_c$;
--   2. on $R_b$: if $a\leftrightarrow c$ in $C$ and also in any configuration $C'$ agreeing with $C$ on $S=S_N(C)$, then either $a\leftrightarrow c$ in $C$ and $b\leftrightarrow c$ in $C'$, or $b\leftrightarrow c$ in $C$ and $a\leftrightarrow c$ in $C'$, by open paths $I\subseteq C$, $J\subseteq C'$ sharing no pair of $S$;
--   3. symmetrically on $R_c$ with the roles of $b$ and $c$ exchanged.
--
--   The exploration is a depth-first search from $a$ that queries one edge at a time and immediately moves along open edges, stopped when $b$ or $c$ is reached ($R_b$: $b$ reached first). Running the search lazily, one edge at a time, guarantees that every pair from the explored region to unexplored vertices is either queried closed or leaves the current search path unqueried, which is what makes the disjoint-witness property hold. Together with the decision-tree BK inequality it yields Gladkov's three-point inequality, eq. (2) of the mission's source.
-- source:
--   N. Gladkov, 'Percolation inequalities and decision trees', Theorem 6.2 (inequality P(u↔z, v↔z)^2 ≤ 8 P(u↔v)P(u↔z)P(v↔z)) and the decision-tree BK inequality behind it; quoted as eq. (2) in de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization, Section 2

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Definitions.hex_02.hex_2e.Def_InflMaxAdapt_Conn

namespace InflMaxAdapt
namespace Gladkov

open FinBern

/-- **Depth-first exploration from `a` stopped at `b` or `c`** (the exploration in the proof of
Gladkov 2024, Thm. 6.2, run edge by edge). There is an exploration of the live edge set `C`
querying one pair at a time (`Sq t C` = first `t` queried pairs; `N` steps suffice) and events
`Rb` ("`b` is reached first") and `Rc` ("`c` is reached first") determined by the queried pairs,
such that `Rb` and `Rc` are disjoint, `Rb ⊆ {a ↔ b}`, `Rc ⊆ {a ↔ c}`, `{a ↔ b} ⊆ Rb ∪ Rc`, and,
on `Rb`, if `a ↔ c` holds both in `C` and in the configuration `C'` that agrees with `C` on the
queried pairs and with an arbitrary `C₂` elsewhere, then `a ↔ c` in `C` and `b ↔ c` in `C'`
(or `b ↔ c` in `C` and `a ↔ c` in `C'`) occur on open-edge witnesses that share no queried
pair; symmetrically on `Rc` with the roles of `b` and `c` exchanged. -/
theorem dfs_exploration {V : Type} [Fintype V] [DecidableEq V] (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (Sq : ℕ → Finset (Sym2 V) → Finset (Sym2 V)) (N : ℕ)
      (Rb Rc : Finset (Sym2 V) → Prop),
      (∀ C, Sq 0 C = ∅) ∧
      (∀ t C, Sq t C ⊆ Sq (t + 1) C) ∧
      (∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1) ∧
      (∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C) ∧
      (∀ C C', C ∩ Sq N C = C' ∩ Sq N C → ((Rb C' ↔ Rb C) ∧ (Rc C' ↔ Rc C))) ∧
      (∀ C, ¬ (Rb C ∧ Rc C)) ∧
      (∀ C, Rb C → Conn C a b) ∧
      (∀ C, Rc C → Conn C a c) ∧
      (∀ C, Conn C a b → Rb C ∨ Rc C) ∧
      (∀ C C₂, Rb C → Conn C a c → Conn (splice (Sq N C) C C₂) a c →
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I a c ∧ Conn J b c) ∨
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I b c ∧ Conn J a c)) ∧
      (∀ C C₂, Rc C → Conn C a b → Conn (splice (Sq N C) C C₂) a b →
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I a b ∧ Conn J c b) ∨
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I c b ∧ Conn J a b)) := by sorry

end Gladkov
end InflMaxAdapt
