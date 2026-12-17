-- Prove2me | Theorems.hex_f5.hex_cd.Thm_EqTransfers_lemma_6_2
-- name    : EqTransfers.lemma_6_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:18:44.677472+00:00
-- url     : https://prove2.me/theorems/f5cd97e5-aa6a-5a2f-b39d-a806faf5f6f4
-- title:
--   Lemma 6.2 — second moment of Algorithm 1's estimate: E‖ũ^(t)‖² ≤ σ_u²/γ, σ_u = AN^{3/2}
-- statement:
--   Run Algorithm 1 for $T$ rounds on a polymatrix game with a symmetric neighbour relation, with $\gamma\in(0,1]$ and $\eta>0$. For every timestep $t\in[T]$,
--   $$\mathbb E\big[\|\tilde u^{(t)}\|^2\big]\le\frac{\sigma_u^2}{\gamma},\qquad\sigma_u:=AN^{3/2},$$
--   where the expectation is over the sampled actions $a^{(1)},\dots,a^{(T)}$ and the norm is Euclidean.
--
--   Differences from the source:
--   - reading: Section 6 polymatrix game with no stated convention on the neighbour relation → IsSymmetricNbr: j ∈ N(i) ↔ i ∈ N(j); reason: Algorithm 1 sends p̃_{j→i} only along j's own edges but player i sums p̃_{j→i} over j ∈ N(i), and the proofs of Lemmas 6.2–6.3 (pp. 33–34) use U_{j,i} for j ∈ N(i); Lemma B.1 and Appendix D take neighbourhoods of undirected graphs. Excluded: directed polymatrix games, each equivalent to a symmetric one by adding zero-utility edges
--   - reading: polymatrix neighbour sets N(i) (p. 6), not said to exclude i → IsPolymatrix requires i ∉ N(i); reason: U_{i,j} is the two-player game between i and a neighbour j (p. 6), so j ≠ i
--   - reading: Algorithm 1's box does not state π^(1) → π^(1) uniform, as in (5.3); reason: Section 6 builds on (5.3) (p. 13), which initializes uniformly; the bound holds along every history whatever the start
--   - encoding: t ∈ [T]; expectation over the algorithm's randomness → t = k + 1 for k : Fin T; alg1Expect, the sum over histories weighted by their probability; reason: Lean convention
--   - encoding: η is the learning rate → hypothesis 0 < η; reason: standing assumption; the bound does not depend on η
-- source:
--   Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers, arXiv:2606.20960v1, Lemma 6.2, p. 18

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_ca.hex_e2.Def_EqTransfers_PGA
import Definitions.hex_2e.hex_05.Def_EqTransfers_Algorithm1

namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

/-- **Lemma 6.2** (Liu, Farina and Ozdaglar, Equilibrium with Internal Transfers,
arXiv:2606.20960v1, Lemma 6.2, p. 18). For any timestep `t ∈ [T]` of Algorithm 1,
`E‖ũ^(t)‖² ≤ σ_u²/γ`, where `σ_u := A N^{3/2}` and `A = max_i |A_i|`.

**Formalization Note.** Polymatrix game with a symmetric neighbour relation (the convention of
Section 6). The run has `T` rounds, exploration `γ ∈ (0,1]` and learning rate `η > 0`;
timestep `t = k + 1` for `k : Fin T`; `ũ^(t) = estimate nbr V γ π^(t) a^(t)`, `‖·‖` Euclidean on
`×_i ℝ^{A_i}`, and `E` is the expectation over the sampled actions `a^(1), …, a^(T)`
(`alg1Expect`). -/
theorem lemma_6_2 (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V) (hsym : IsSymmetricNbr nbr)
    (T : ℕ) (γ η : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (k : Fin T) :
    alg1Expect nbr V η γ T
        (fun w => sqNorm (estimate nbr V γ (alg1Pi nbr V η γ T w ((k : ℕ) + 1)) (w k))) ≤
      ((maxActions S : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 / γ := by sorry

end EqTransfers
