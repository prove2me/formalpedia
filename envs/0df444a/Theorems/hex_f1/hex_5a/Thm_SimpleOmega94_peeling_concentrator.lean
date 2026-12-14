-- Prove2me | Theorems.hex_f1.hex_5a.Thm_SimpleOmega94_peeling_concentrator
-- name    : SimpleOmega94.peeling_concentrator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:02:44.66389+00:00
-- url     : https://prove2.me/theorems/f15a9f63-164d-5a9b-ba79-64f82095dc52
-- title:
--   Peeling expander and cascaded O(log* alpha)-stage concentrator (Lemma 6.4)
-- statement:
--   We establish the existence of peeling expanders and cascaded $O(\log^* \alpha)$-stage concentrators used to route sparse subsets without congestion:
--
--   1. **One-stage peeling expander:** For all integers $s \ge 1$, $\alpha \ge 1$, and $L \le 2\alpha s$, setting $d = 2\lceil\log_2(32\alpha)\rceil \ge 10$ and $R = 128 d s$, there exists a bipartite graph between $\{0, \dots, L-1\}$ and $\{0, \dots, R-1\}$ of left-degree at most $d$ such that every nonempty subset $S$ of size at most $s$ has strictly more than $\lfloor d|S|/2\rfloor$ unique neighbors (hence strictly more than $\lfloor |S|/2\rfloor$ vertices in $S$ with a unique neighbor). Consequently, canonical greedy peeling terminates in $\lceil\log_2(s+1)\rceil$ rounds and produces an edge-respecting injection from any $A$ of size at most $s$ into the right layer.
--   2. **Cascaded concentrator:** For every $\alpha \ge 1$, there exists a constant $C_\alpha$ independent of $s$ such that for every $s \ge 1$, there exists a $k$-stage layered graph with $k \le \alpha$ and $k = 0$ or $2^{\uparrow\uparrow(k-1)}(4) < \alpha$ whose layer sizes strictly decrease from $n_0 = \alpha s$ down to $n_k \le 2^{13} s$, whose total edge count obeys
--   $$\sum_{t=0}^{k-1} n_t d_t \le C_\alpha s,$$
--   and which supports deterministic stage-by-stage edge-respecting injective routing of every subset $A$ of size at most $s$ to the final layer.
--
--   These concentrators supply the sparse load-balancing engine for Bridge 3 (wide routing and subquadratic sorting) in the lower bound $\omega_F \ge 9/4$.

import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace SimpleOmega94

/-- Peeling concentrator (Lemma 6.4):
(1) **One-stage peeling expander existence**: for any `s ≥ 1`, `α ≥ 1`, and `L ≤ 2 * α * s`,
putting `d = 2 * Nat.clog 2 (32 * α) ≥ 10` and `R = 128 * d * s`, there exists a bipartite graph
`adj : Fin L → Finset (Fin R)` of left-degree at most `d` such that every nonempty `S` of size
at most `s` has `> (d * S.card) / 2` unique neighbors (so `> S.card / 2` vertices of `S` have a
unique neighbor), and canonical greedy peeling (matching every remaining vertex with a degree-1
neighbor to its minimum such neighbor) terminates in `Nat.clog 2 (s + 1)` rounds and yields an
edge-respecting injection from any `A` (`A.card ≤ s`) into `Fin R`.
(2) **Cascaded `O(log* α)`-stage concentrator**: for every `α ≥ 1` there exists `C_α` (independent
of `s`) such that for every `s ≥ 1` there exists a layered graph of `k` stages (`k ≤ α` and
`k = 0 ∨ (fun x => 2 ^ x)^[k - 1] 4 < α`) with strictly shrinking stage sizes from `α * s` down
to `≤ 2 ^ 13 * s`, total edge-count bound `≤ C_α * s`, and a deterministic stage-by-stage
edge-respecting injective routing of any `A` (`A.card ≤ s`) into the output layer. -/
theorem peeling_concentrator :
    (∀ (s α L : ℕ), 1 ≤ s → 1 ≤ α → L ≤ 2 * α * s →
      let d : ℕ := 2 * Nat.clog 2 (32 * α)
      let R : ℕ := 128 * d * s
      10 ≤ d ∧
      ∃ adj : Fin L → Finset (Fin R),
        (∀ u : Fin L, (adj u).card ≤ d) ∧
        (∀ S : Finset (Fin L), S.Nonempty → S.card ≤ s →
          (d * S.card) / 2 <
            ((Finset.univ : Finset (Fin R)).filter
              (fun v => (S.filter (fun u => v ∈ adj u)).card = 1)).card ∧
          S.card / 2 <
            (S.filter (fun u =>
              ((adj u).filter
                (fun v => (S.filter (fun w => v ∈ adj w)).card = 1)).Nonempty)).card) ∧
        (let peelStep :
            Finset (Fin L) × (Fin L → Option (Fin R)) →
              Finset (Fin L) × (Fin L → Option (Fin R)) := fun st =>
          let uniq : Fin L → Finset (Fin R) := fun u =>
            (adj u).filter (fun v => (st.1.filter (fun w => v ∈ adj w)).card = 1)
          (st.1.filter (fun u => ¬ (uniq u).Nonempty),
           fun u =>
             if h : u ∈ st.1 ∧ (uniq u).Nonempty then some ((uniq u).min' h.2) else st.2 u)
         let peel : Finset (Fin L) → Fin L → Option (Fin R) := fun A =>
           (peelStep^[Nat.clog 2 (s + 1)] (A, fun _ => none)).2
         ∀ A : Finset (Fin L), A.card ≤ s →
           (∀ u ∈ A, ∃ v ∈ adj u, peel A u = some v) ∧
           (∀ u₁ ∈ A, ∀ u₂ ∈ A, peel A u₁ = peel A u₂ → u₁ = u₂))) ∧
    (∀ (α : ℕ), 1 ≤ α →
      ∃ C_α : ℕ, ∀ (s : ℕ), 1 ≤ s →
        ∃ (k : ℕ) (n : Fin (k + 1) → ℕ) (hn0 : n 0 = α * s)
          (maxDeg : Fin k → ℕ)
          (adj : (t : Fin k) → Fin (n t.castSucc) → Finset (Fin (n t.succ)))
          (route : Finset (Fin (α * s)) → Fin (α * s) → Option (Fin (n (Fin.last k))))
          (path : Finset (Fin (α * s)) → Fin (α * s) → (t : Fin (k + 1)) → Option (Fin (n t))),
          k ≤ α ∧
          (k = 0 ∨ (fun x => 2 ^ x)^[k - 1] 4 < α) ∧
          n (Fin.last k) ≤ 2 ^ 13 * s ∧
          (∀ t : Fin k, n t.succ < n t.castSucc) ∧
          (∀ (t : Fin k) (u : Fin (n t.castSucc)), (adj t u).card ≤ maxDeg t) ∧
          (∑ t : Fin k, n t.castSucc * maxDeg t ≤ C_α * s) ∧
          (∀ A : Finset (Fin (α * s)), A.card ≤ s →
            (∀ u ∈ A, path A u 0 = some (u.cast hn0.symm)) ∧
            (∀ u ∈ A, path A u (Fin.last k) = route A u) ∧
            (∀ u ∈ A, ∀ t : Fin k, ∃ v w,
              path A u t.castSucc = some v ∧ path A u t.succ = some w ∧ w ∈ adj t v) ∧
            (∀ u ∈ A, (route A u).isSome) ∧
            (∀ u₁ ∈ A, ∀ u₂ ∈ A, route A u₁ = route A u₂ → u₁ = u₂))) := by
  sorry

end SimpleOmega94
