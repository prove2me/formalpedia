-- Prove2me | Theorems.hex_db.hex_84.Thm_FullHolant_Supplement_lemma_F_6_11_termination
-- name    : FullHolant.Supplement.lemma_F_6_11_termination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:14:42.736641+00:00
-- url     : https://prove2.me/theorems/db842801-264d-5e57-9cb7-2eb1bc73c2d9
-- title:
--   Lemma F.6.11 (termination core) — no infinite sequence of strict updates under a uniform group-order bound
-- statement:
--   Let $G$ be a group and $C_0 \in \mathbb N$. There is no infinite sequence $(H_0, \nu_0), (H_1, \nu_1), \dots$ such that
--
--   1. every $H_i$ is a finite subgroup of $G$ with $|H_i| \le C_0$, and every $\nu_i$ is an integer at least three;
--   2. every update satisfies
--   $$H_i \subseteq H_{i+1}, \qquad \nu_{i+1} \le \nu_i,$$
--   with $H_i \ne H_{i+1}$ or $\nu_{i+1} \ne \nu_i$, so at least one of the two inequalities is strict.
--
--   In the height-one construction, $G = \mathrm{PGL}_2(L_0)$ over the fixed number field $L_0$, $H_i$ is the transfer group of the current signature set in the original basis, and $\nu_i$ is the minimum arity at least three of an irreducible member. The uniform order bound $C_0 = \max\{2M_0, 60\}$ comes from bounded torsion and the classification of finite subgroups of $\mathrm{PGL}_2(\mathbb C)$ (Proposition F.6.6). This lemma is the termination argument: the potential $(C_0 - |H_i|) + \nu_i$ strictly decreases.
--
--   **Formalization Note.** The uniform bound $C_0$ on the group orders is a hypothesis here; deriving it for $\mathrm{PGL}_2(L_0)$ is the separate torsion argument. Group orders are the cardinalities (`Set.ncard`) of the finite subgroup carriers.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.11 (Termination of the strict updates) and its proof ('every finite subgroup of PGL2(L0) has order at most C0 = max{2M0, 60}. For a sequence in the statement, define Φi = (C0 − |Hi|) + (νi − 3) ∈ Z≥0. The inclusions and inequalities make Φi nonincreasing, and the strict condition decreases it by at least one at every update. Hence the sequence has at most Φ0 updates'), pp.F-34–F-35 (PDF pp.52–53).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_11_termination
    {G : Type} [Group G] (C₀ : ℕ) :
    ¬ ∃ (H : ℕ → Subgroup G) (ν : ℕ → ℕ),
      (∀ i, (H i : Set G).Finite ∧ (H i : Set G).ncard ≤ C₀ ∧ 3 ≤ ν i) ∧
      (∀ i, H i ≤ H (i + 1) ∧ ν (i + 1) ≤ ν i ∧ (H i ≠ H (i + 1) ∨ ν (i + 1) ≠ ν i)) := by sorry

end FullHolant.Supplement
