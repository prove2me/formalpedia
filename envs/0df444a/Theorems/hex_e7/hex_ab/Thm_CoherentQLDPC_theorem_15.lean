-- Prove2me | Theorems.hex_e7.hex_ab.Thm_CoherentQLDPC_theorem_15
-- name    : CoherentQLDPC.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:04.89511+00:00
-- url     : https://prove2.me/theorems/e7abc6b7-ad61-5fad-a0d2-75ff4b54fa08
-- title:
--   Theorem 15 — optimal recovery threshold for local CPTP noise
-- statement:
--   Take the code family and $\chi$ of Theorem 14 and set $q(p)=2\chi\sqrt{2p}$. A local CPTP noise $\Phi$ has depth $D$, support bound $r$, and strength $\tfrac12\|\Phi_\alpha-\mathrm{id}_{S_\alpha}\|_\diamond\le p$ at every location; $\varepsilon^\star_n(\Phi,p)$ is the optimal recovery error of $\mathcal M\circ\Phi\circ\mathcal E$, the recovery acting on $S\otimes P$ only.
--
--   **Theorem 15 (local CPTP error threshold).**
--
--   1. For every member, every $p\ge0$ with $q=q(p)<1$ and every such $\Phi$,
--   $$\varepsilon^\star_n(\Phi,p)\le2\sqrt{\frac{D}{\chi(1-q)}}\;\sqrt n\;q^{\,d_n/(2r)}.$$
--   2. If $d_n\ge c_d\log n$ for every member ($c_d>0$), then $\lim_{n\to\infty}\sup_\Phi\varepsilon^\star_n(\Phi,p)=0$ for every $0\le p<p_{\rm th}=e^{-2r/c_d}/(8\chi^2)$.
--   3. If $d_n/\log n\to\infty$, the same limit holds for every $0\le p<p_{\rm th}=1/(8\chi^2)$.
--
--   The coherent-noise threshold therefore extends to arbitrary local CPTP faults.
--
--   Differences from the source:
--   - generalization: a code family with one member for each block length n, n → ∞ → a sequence of codes indexed by i with block lengths N i → ∞; reason: every family of the paper is such a sequence (N i = the i-th block length); the statements only use the members and n → ∞
--   - generalization: d_n is the distance of the n-th code → any d_i ≥ 1 such that every Pauli of weight < d_i commuting with all generators acts on the code space as a scalar; reason: the true distance satisfies this (and is ≥ 1); the bounds decrease in d_i, so the statement with the true distance follows
--   - reading: d_n = Ω(log n) for every n; d_n = ω(log n) → clause hypotheses: d_i ≥ c_d log N_i for every i with c_d > 0, resp. d_i / log N_i → ∞; reason: these are the forms used by the two cases of the threshold formula
--   - generalization: (B77) for 0 ≤ p < p_th under d_n = Ω(log n) → (B77) for every p ≥ 0 with q(p) < 1, without the distance-growth hypothesis; reason: the proof gives (B77) whenever q(p) < 1, which every p < p_th satisfies
--   - encoding: sup_U ε ≤ b and lim_{n→∞} sup_U ε = 0 → ∀ U, ε ≤ b, and ∀ ε > 0 ∃ i₀ ∀ i ≥ i₀ ∀ U, ε ≤ ε; reason: the bound uniform in U is the bound on the supremum, and the uniform limit is lim sup_U = 0
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Theorem 15, eqs. (B76)–(B78), p. 14

import Mathlib
import Definitions.hex_cd.hex_3f.Def_CoherentQLDPC_LocalNoise

open Matrix Filter
open scoped ENNReal

namespace CoherentQLDPC

/-- **Theorem 15 (local CPTP error threshold)**, arXiv:2609.20537v1, p. 14. Same code family and
`χ` as in Theorem 14, `q(p) = 2χ√(2p)`. (a) For every member, every `p ≥ 0` with `q(p) < 1` and
every local CPTP noise `Φ` of depth `D`, support bound `r` and strength
`½‖Φ_α − id_{S_α}‖_⋄ ≤ p`, `ε⋆_n(Φ, p) ≤ 2 √(D/(χ(1 − q))) √n q^{d_n/(2r)}` (B77);
(b) `lim_n sup_Φ ε⋆_n(Φ, p) = 0` for every `0 ≤ p < p_th`, with `p_th = e^{−2r/c_d}/(8χ²)` if
`d_n ≥ c_d log n` and `p_th = 1/(8χ²)` if `d_n / log n → ∞` (B78). -/
theorem theorem_15 (w ℓ D r : ℕ) (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (hr : 1 ≤ r)
    (N : ℕ → ℕ) (C : (i : ℕ) → StabilizerCode (N i)) (d : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hC : ∀ i, (C i).IsValid) (hLDPC : ∀ i, (C i).IsLDPC w ℓ)
    (hd : ∀ i, 1 ≤ d i ∧ (C i).DistanceAtLeast (d i)) :
    (∀ (i : ℕ) (p : ℝ), 0 ≤ p → 2 * chi w ℓ D r * Real.sqrt (2 * p) < 1 →
      ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
        optErrCPTP (C i) Φ ≤
          ENNReal.ofReal (2 * Real.sqrt (D / (chi w ℓ D r * (1 - 2 * chi w ℓ D r * Real.sqrt (2 * p))))
            * Real.sqrt (N i) * (2 * chi w ℓ D r * Real.sqrt (2 * p)) ^ ((d i : ℝ) / (2 * r)))) ∧
    (∀ cd : ℝ, 0 < cd → (∀ i, cd * Real.log (N i) ≤ d i) →
      ∀ p : ℝ, 0 ≤ p → p < Real.exp (-(2 * r / cd)) / (8 * chi w ℓ D r ^ 2) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
          optErrCPTP (C i) Φ ≤ ENNReal.ofReal ε) ∧
    (Tendsto (fun i => (d i : ℝ) / Real.log (N i)) atTop atTop →
      ∀ p : ℝ, 0 ≤ p → p < 1 / (8 * chi w ℓ D r ^ 2) →
        ∀ ε : ℝ, 0 < ε → ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ Φ : LocalNoise (N i) D r, Φ.StrengthLE p →
          optErrCPTP (C i) Φ ≤ ENNReal.ofReal ε) := by sorry

end CoherentQLDPC
