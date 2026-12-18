-- Prove2me | Theorems.hex_ef.hex_99.Thm_ThermalMPSChain_lemma_8_4
-- name    : ThermalMPSChain.lemma_8_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:32.744232+00:00
-- url     : https://prove2.me/theorems/ef995f45-57c2-536f-96ce-c56759d5a9e0
-- title:
--   Lemma 8.4 — Araki expansional = M(I+E), ‖M‖, ‖M⁻¹‖ ≤ exp(exp(9βK)), shell decomposition of E
-- statement:
--   Let $H$ be a geometrically $K$-local Hamiltonian on $n\ge1$ qubits, $\beta\ge1/2$, $m\ge K$ an integer, $H_{[1,m]}=\sum_{j=1}^{m-K+1}H_j$, $\Lambda=\exp(\exp(9\beta K))$ and $M=e^{-\beta H_{[1,m]}}e^{\beta(H_{[1,m]}-H_1)}$. Then $M$ is supported on $[m]$, invertible, $\|M\|\le\Lambda$, $\|M^{-1}\|\le\Lambda$, and $e^{-\beta H}e^{\beta(H-H_1)}=M(I+E)$ with $E=M^{-1}e^{-\beta H}e^{\beta(H-H_1)}-I$. Moreover
--   $$E=\sum_{t=\lceil m/K\rceil}^\infty\frac{\beta^t}{t!}\sum_{\ell=m+1}^nE'_{t,\ell},\qquad\|E'_{t,\ell}\|\le\Lambda\,2^tP_{t,\ell},\quad\operatorname{supp}(E'_{t,\ell})\subseteq[\ell],$$
--   for the operators $E'_{t,\ell}=M^{-1}E_{t,\ell}$ of the proof.
--
--   Differences from the source:
--   - generalization: there exist E′_{t,ℓ} with the shell decomposition and bounds → the explicit E′_{t,ℓ} = M⁻¹E_{t,ℓ} of the proof (`shellTerm`), with the support and norm bounds for every t; reason: a witness for the existential statement; it specializes to the source
--   - encoding: M⁻¹ (invertibility implicit) → IsUnit M stated as a conclusion and M⁻¹ the matrix inverse; reason: makes the inverse meaningful; the source asserts M is invertible in the proof
--   - encoding: the series Σ_{t=⌈m/K⌉}^∞ → HasSum over t ≥ ⌈m/K⌉ = ⌊(m+K−1)/K⌋ (index shifted); reason: Lean's notion of a convergent series; same statement
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 8.4, p. 21 (PDF p. 23)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 8.4 (Tail bounds for the Araki expansional).** arXiv:2602.13386v2, Lemma 8.4, p. 21.

For a geometrically `K`-local Hamiltonian `H` on `n ≥ 1` qubits, `β ≥ 1/2` and an integer
`m ≥ K`, let `H_{[1,m]} = ∑_{j=1}^{m-K+1} H_j`, `Λ = exp(exp(9βK))` and
`M = e^{-βH_{[1,m]}} e^{β(H_{[1,m]} - H₁)}`. Then `M` is supported on `[m]`, `M` is invertible with
`‖M‖ ≤ Λ` and `‖M^{-1}‖ ≤ Λ`, and `e^{-βH} e^{β(H-H₁)} = M(I + E)` with
`E = M^{-1} e^{-βH} e^{β(H-H₁)} - I`. Moreover `E` has the shell decomposition
`E = ∑_{t=⌈m/K⌉}^∞ (β^t/t!) ∑_{ℓ=m+1}^n E'_{t,ℓ}` with `supp E'_{t,ℓ} ⊆ [ℓ]` and
`‖E'_{t,ℓ}‖ ≤ Λ 2^t P_{t,ℓ}`.

**Formalization Note.** Stated for the explicit `E'_{t,ℓ} = M^{-1} E_{t,ℓ}` of the proof
(`shellTerm`), which implies the existential statement; the support and norm bounds hold for every
`t`. The series is a `HasSum` over `t ≥ ⌈m/K⌉ = (m + K - 1)/K` (index `t` is the paper's
`t + ⌈m/K⌉`). -/
theorem lemma_8_4 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) (m : ℕ)
    (hm : K ≤ m) :
    IsSupportedOn (H.arakiM β m) (prefixSet n m) ∧ IsUnit (H.arakiM β m) ∧
    opNorm (H.arakiM β m) ≤ Real.exp (Real.exp (9 * β * K)) ∧
    opNorm (H.arakiM β m)⁻¹ ≤ Real.exp (Real.exp (9 * β * K)) ∧
    H.araki β = H.arakiM β m * (1 + H.arakiResidual β m) ∧
    (∀ t : ℕ, ∀ ℓ ∈ Finset.Icc (m + 1) n,
      IsSupportedOn (H.shellTerm β m t ℓ) (prefixSet n ℓ) ∧
        opNorm (H.shellTerm β m t ℓ) ≤
          Real.exp (Real.exp (9 * β * K)) * 2 ^ t * (growthCount K n t ℓ : ℝ)) ∧
    HasSum (fun t : ℕ => (β ^ (t + (m + K - 1) / K) / ((t + (m + K - 1) / K)! : ℝ)) •
        ∑ ℓ ∈ Finset.Icc (m + 1) n, H.shellTerm β m (t + (m + K - 1) / K) ℓ)
      (H.arakiResidual β m) := by sorry

end ThermalMPSChain
