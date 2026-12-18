-- Prove2me | Theorems.hex_e9.hex_f5.Thm_CoherentQLDPC_theorem_14
-- name    : CoherentQLDPC.theorem_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:07.394489+00:00
-- url     : https://prove2.me/theorems/e9f517bb-0a68-52f1-a5c7-5edd741920dc
-- title:
--   Theorem 14 — optimal recovery threshold for local coherent errors on qLDPC codes
-- statement:
--   Fix positive integers $w,\ell,D,r$ and set
--   $$\chi=\max\{1,\ e(D[\ell(w-1)+1]r-1)\},\qquad q(\eta)=2\chi\sin|\eta|.$$
--   Consider a family of stabilizer codes whose $n$-qubit member has generators of weight at most $w$, every qubit in at most $\ell$ generator supports, and distance $d_n$, with $n\to\infty$ along the family. For a local coherent error $U$ of depth $D$ and support bound $r$, let $\varepsilon^\star_n(U,\eta)=\inf_R\tfrac12\|R\circ\mathcal M\circ\mathrm{Ad}_U\circ\mathcal E-\mathrm{id}_A\|_\diamond$ be the optimal recovery error.
--
--   **Theorem 14 (optimal recovery threshold).**
--
--   1. For every member, every $|\eta|\le\pi/2$ with $q=q(\eta)<1$ and every local coherent error $U$,
--   $$\varepsilon^\star_n(U,\eta)\le2\sqrt{\frac{D}{\chi(1-q)}}\;\sqrt n\;q^{\,d_n/(2r)}.$$
--   2. If $d_n\ge c_d\log n$ for every member, with $c_d>0$, then for every $|\eta|<\eta_{\rm th}=\arcsin\!\big(e^{-r/c_d}/(2\chi)\big)$,
--   $$\lim_{n\to\infty}\sup_U\varepsilon^\star_n(U,\eta)=0.$$
--   3. If $d_n/\log n\to\infty$, the same limit holds for every $|\eta|<\eta_{\rm th}=\arcsin\!\big(1/(2\chi)\big)$.
--
--   The supremum ranges over all local coherent errors of depth $D$ and support bound $r$ at the fixed angle $\eta$, and the recovery is optimized separately for each $U$. This is the main result: every stabilizer qLDPC family with logarithmic distance has a nonzero code-capacity threshold against arbitrary local coherent noise, with logical error exponentially small in the distance.
--
--   **Formalization Note** The family is a sequence of codes indexed by $i$, with block lengths $N_i\to\infty$. Below the threshold the convergence holds for each fixed $\eta$; a uniform exponential rate is Theorem 1.
--
--   Differences from the source:
--   - generalization: a code family with one member for each block length n, n → ∞ → a sequence of codes indexed by i with block lengths N i → ∞; reason: every family of the paper is such a sequence (N i = the i-th block length); the statements only use the members and n → ∞
--   - generalization: d_n is the distance of the n-th code → any d_i ≥ 1 such that every Pauli of weight < d_i commuting with all generators acts on the code space as a scalar; reason: the true distance satisfies this (and is ≥ 1); the bounds decrease in d_i, so the statement with the true distance follows
--   - generalization: gates e^{−iηh} with 1 ≤ |supp h| ≤ r, supports pairwise disjoint within a layer → each location has a designated support S_α (nonempty, |S_α| ≤ r, pairwise disjoint within a layer) on which h_α is supported; H and S_B are built from the S_α; reason: taking S_α = supp h_α gives exactly the paper's class; the arguments use only the sets S_α
--   - reading: d_n = Ω(log n) for every n; d_n = ω(log n) → clause hypotheses: d_i ≥ c_d log N_i for every i with c_d > 0, resp. d_i / log N_i → ∞; reason: these are the forms used by the two cases of the threshold formula
--   - generalization: the bound (B68) for |η| < η_th under d_n = Ω(log n) → the bound for every |η| ≤ π/2 with q(η) < 1, without the distance-growth hypothesis; reason: (B65) is proved for every allowed U whenever q < 1, and |η| < η_th implies q(η) < 1
--   - reading: "there exists a constant q_th … whenever |η| < η_th" (q_th unused) and the proof's undefined q_0 → η_th as in (B70) and q_0 = q(η); reason: q_th = 2χ sin η_th; for fixed η below threshold the proof's estimates hold with q_0 = q(η)
--   - encoding: sup_U ε ≤ b and lim_{n→∞} sup_U ε = 0 → ∀ U, ε ≤ b, and ∀ ε > 0 ∃ i₀ ∀ i ≥ i₀ ∀ U, ε ≤ ε; reason: the bound uniform in U is the bound on the supremum, and the uniform limit is lim sup_U = 0
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 14, eqs. (B66)–(B70), p. 14

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix Filter
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 14 (optimal recovery threshold)**, arXiv:2609.20537v1, p. 14. Fix positive integers
`w, ℓ, D, r`, `χ = max{1, e(D[ℓ(w − 1) + 1]r − 1)}` and `q(η) = 2χ sin|η|`. For a family of
stabilizer codes (member `i` on `N i` qubits, `N i → ∞`, generators of weight `≤ w`, each qubit in
`≤ ℓ` generators, distance at least `d i ≥ 1`):
(a) for every member, every `|η| ≤ π/2` with `q(η) < 1` and every local coherent error `U` of depth
`D` and support bound `r`, `ε⋆_n(U, η) ≤ 2 √(D/(χ(1 − q))) √n q^{d_n/(2r)}` (B68);
(b) if `d_n ≥ c_d log n` for every member (`c_d > 0`), then for every `|η| < arcsin(e^{−r/c_d}/(2χ))`,
and if `d_n / log n → ∞`, then for every `|η| < arcsin(1/(2χ))`,
`sup_U ε⋆_n(U, η) → 0` as `n → ∞` (B69), (B70). -/
theorem theorem_14 (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i)) :
    (∀ (i : ℕ) (η : ℝ), |η| ≤ Real.pi / 2 → 2 * chi w ℓ D r * Real.sin |η| < 1 →
      ∀ U : Circuit (N i) D r,
        optErrCoherent (C i) U η ≤
          ENNReal.ofReal (2 * Real.sqrt (D / (chi w ℓ D r * (1 - 2 * chi w ℓ D r * Real.sin |η|)))
            * Real.sqrt (N i) * (2 * chi w ℓ D r * Real.sin |η|) ^ ((d i : ℝ) / (2 * r)))) ∧
    (∀ cd : ℝ, 0 < cd → (∀ i, cd * Real.log (N i) ≤ d i) →
      ∀ η : ℝ, |η| < Real.arcsin (Real.exp (-(r / cd)) / (2 * chi w ℓ D r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ U : Circuit (N i) D r,
          optErrCoherent (C i) U η ≤ ENNReal.ofReal ε) ∧
    (Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop →
      ∀ η : ℝ, |η| < Real.arcsin (1 / (2 * chi w ℓ D r)) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ U : Circuit (N i) D r,
          optErrCoherent (C i) U η ≤ ENNReal.ofReal ε) := by sorry

end CoherentQLDPC
