-- Prove2me | Theorems.hex_f3.hex_3b.Thm_SFHeisGap_theorem_1_remark
-- name    : SFHeisGap.theorem_1_remark
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:16.649104+00:00
-- url     : https://prove2.me/theorems/f33be1c0-a70b-5986-9e1e-dc97741049e0
-- title:
--   Remark after the proof of Theorem 1 — $E_2-E_1\ge2\mu$ for any Hermitian $H$ with $e^{-\beta(H+\mu\sum_iZ_i)}\in LY(1)$ for small $\beta\ge0$
-- statement:
--   Let $H$ be any Hermitian $n$-qubit operator, $n\ge1$, $\mu>0$, $M=\mu\sum_{i=1}^nZ_i$ and $H_0=H+M$, and suppose $e^{-\beta H_0}\in LY(1)$ for all $\beta\in[0,\beta_0]$ (some $\beta_0>0$). Then for every $\beta\in(0,\beta_0]$ the operator $A_\beta=e^{\beta M/2}e^{-\beta H_0}e^{\beta M/2}$ is positive definite, lies in $LY(e^{\beta\mu})$, and its eigenvalues $\lambda_1(\beta)\ge\lambda_2(\beta)$ (with multiplicity) satisfy $-\frac1\beta\log\frac{\lambda_2(\beta)}{\lambda_1(\beta)}\ge2\mu$ (8); $-\frac1\beta\log\frac{\lambda_2(\beta)}{\lambda_1(\beta)}\to E_2-E_1$ as $\beta\to0^+$; and therefore $E_2-E_1\ge2\mu$, where $E_1\le E_2$ are the two smallest eigenvalues of $H$ counted with multiplicity.
--
--   Differences from the source:
--   - reading: µ in M = µ Σ_i Z_i (the µ of the proof of Theorem 1) → µ > 0; reason: the remark refers to "the above proof", which sets µ > 0 ("Assume wlog that µ > 0 since otherwise there is nothing to prove") before defining M; the excluded µ = 0 makes the conclusion E_2 − E_1 ≥ 0 trivial
--   - encoding: any Hamiltonian H on n qubits → a Hermitian H : QOp n with 1 ≤ n; reason: a Hamiltonian is Hermitian, and E_2 exists only when 2^n ≥ 2
--   - encoding: for all small enough β ≥ 0 → for all β ∈ [0, β₀], for a given β₀ > 0 (the theorem holds for every such β₀); reason: 'small enough' means on some interval [0, β₀]
--   - encoding: −(1/β) log(λ_2(β)/λ_1(β)) = E_2 − E_1 + O(β), letting β → 0 → Tendsto of −(1/β) log(λ_2(β)/λ_1(β)) to E_2 − E_1 as β → 0⁺; reason: the O(β) expansion is used only through this limit
--   - encoding: E_1 ≤ E_2 ≤ ⋯ ≤ E_{2^n}, the eigenvalues of H → eigE H k: the k-th entry of the roots of the characteristic polynomial (with multiplicity, real parts) sorted increasingly; reason: H is Hermitian, so its characteristic roots are real and counted with multiplicity; same values
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Remark after the proof of Theorem 1, p. 5

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Remark after the proof of Theorem 1** (arXiv:2607.14401v1, p. 5), with the two steps of that
proof it rests on. Let `H` be any Hermitian `n`-qubit operator (`n ≥ 1`), `µ > 0`,
`M = µ ∑_{i=1}^n Z_i` and `H_0 = H + M`, and suppose `e^{−βH_0} ∈ LY(1)` for all `β ∈ [0, β₀]`
(some `β₀ > 0`: "all small enough `β ≥ 0`"). Then:
* for every `β ∈ (0, β₀]`, `A_β = e^{βM/2} e^{−βH_0} e^{βM/2}` is positive definite, lies in
  `LY(e^{βµ})`, and its eigenvalues `λ_1(β) ≥ λ_2(β)` (with multiplicity) satisfy
  `−(1/β) log(λ_2(β)/λ_1(β)) ≥ 2µ` (8);
* `−(1/β) log(λ_2(β)/λ_1(β)) → E_2 − E_1` as `β → 0⁺`;
* hence `E_2 − E_1 ≥ 2µ`, where `E_1 ≤ E_2` are the two smallest eigenvalues of `H` counted with
  multiplicity. -/
theorem theorem_1_remark {n : ℕ} (hn : 1 ≤ n) (H : QOp n) (hH : H.IsHermitian) (μ : ℝ)
    (hμ : 0 < μ) (β₀ : ℝ) (hβ₀ : 0 < β₀)
    (hLY : ∀ β ∈ Set.Icc (0 : ℝ) β₀,
      IsLY 1 (flatten (NormedSpace.exp (-(β : ℂ) • (H + (μ : ℂ) • sumZ n))))) :
    let A : ℝ → QOp n := fun β =>
      NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n) *
        NormedSpace.exp (-(β : ℂ) • (H + (μ : ℂ) • sumZ n)) *
        NormedSpace.exp (((β * μ / 2 : ℝ) : ℂ) • sumZ n)
    (∀ β ∈ Set.Ioc (0 : ℝ) β₀,
      (A β).PosDef ∧ IsLY (Real.exp (β * μ)) (flatten (A β)) ∧
        2 * μ ≤ -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1)) ∧
      Filter.Tendsto (fun β : ℝ => -(1 / β) * Real.log (eigLam (A β) 2 / eigLam (A β) 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (eigE H 2 - eigE H 1)) ∧
      2 * μ ≤ eigE H 2 - eigE H 1 := by sorry

end SFHeisGap
