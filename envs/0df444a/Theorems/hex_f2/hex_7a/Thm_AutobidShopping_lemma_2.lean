-- Prove2me | Theorems.hex_f2.hex_7a.Thm_AutobidShopping_lemma_2
-- name    : AutobidShopping.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:18:11.614476+00:00
-- url     : https://prove2.me/theorems/f27a232c-070f-52a1-a8ee-0da85d827a4d
-- title:
--   Lemma 2 — revenue covers the layered value of displaced optimal items (corrected: bids b = αv with α_i ≥ 1)
-- statement:
--   Let $M\in\{GSP,VCG\}$, $b_{ij}=\alpha_i v_{ij}$ with $\alpha_i\ge1$ for every bidder, and $a$ a ranking valid under $b$. There exists an optimal ranking $a_{opt}$ with respect to the true values ($\mathrm{Wel}(a_{opt})=\mathrm{Wel}_{opt}$) such that
--   $$\mathrm{Rev}^{M}(a,b)\ \ge\ \sum_{k=1}^K (c_k-c_{k+1})\sum_{(i,j)\in S_k(a_{opt})\setminus S_k(a)} v_{ij},\qquad c_{K+1}=0,$$
--   where $S_k(a)$ is the set of items in the first $k$ ranks of $a$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - correction: Fix bids b (arbitrary) and a valid allocation a under b → b = uniformBids α v (b_ij = α_i v_ij) with α_i ≥ 1 for every bidder i, every cap; a valid under b; reason: as printed the claim is false: n = 2, m = 1, K = 1, c_1 = 1, v_11 = 1, v_21 = 0, bids b = (0, 0), a ranks (2,1) first (valid by the tie): Rev^GSP = Rev^VCG = 0 < 1 = RHS; the proofs use b_ij = α_i v_ij ≥ v_ij ('Since multipliers satisfy α_i' ≥ 1', p. 16; 'b_ij ≥ v_ij', p. 18), the uniform bids of Section 2.4; see DISPROOF.md
--   - encoding: Σ_{k=1}^K (c_k − c_{k+1}) Σ_{S_k(a_opt) \ S_k(a)} v_ij with c_{K+1} = 0 → Σ over k : Fin K of (c k − ctr c (k+1)) · Σ over topSet aopt (k+1) \ topSet a (k+1) of v; reason: 0-based slot index; ctr c K = 0 is c_{K+1} = 0
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Lemma 2, p. 13

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

namespace AutobidShopping

open Finset

/-- **Lemma 2** (corrected: uniform bids `b = αv` with `α_i ≥ 1`) (Dütting, Li, Paes Leme,
Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Lemma 2,
p. 13). Let `M ∈ {GSP, VCG}`. Fix bids `b` and a valid allocation `a ∈ Ω` under `b`. There exists
an optimal allocation `a_opt` with respect to the true valuations such that
`Rev^M(a, b) ≥ Σ_{k=1}^K (c_k − c_{k+1}) · Σ_{(i,j) ∈ S_k(a_opt) \ S_k(a)} v_ij`, with
`c_{K+1} = 0`.

**Formalization Note.** The printed "fix bids `b`" is false for arbitrary bids (bids `0` with a
valuable item ranked last by a tie give `Rev = 0 < RHS`, see DISPROOF.md); the proofs (pp. 16, 18)
use `b_ij = α_i v_ij ≥ v_ij`, i.e. the uniform bids of Section 2.4 with `α_i ≥ 1`. The statement
is for those bids, every `α ∈ [1, ∞)^n` (every cap `A`). Index `k : Fin K` is the paper's
`k + 1`; `ctr c (k + 1)` is `c_{k+2}`, which is `0` for the last slot (`c_{K+1} = 0`).
"Optimal" means `Wel(a_opt) = Wel_opt`. -/
theorem lemma_2 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (M : Mechanism) (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    ∃ aopt : Alloc n m, welfare v c aopt = optWelfare v c ∧
      ∑ k : Fin K, (c k - ctr c ((k : ℕ) + 1)) *
          ∑ x ∈ topSet aopt ((k : ℕ) + 1) \ topSet a ((k : ℕ) + 1), v x ≤
        revenue M c (uniformBids α v) a := by sorry

end AutobidShopping
