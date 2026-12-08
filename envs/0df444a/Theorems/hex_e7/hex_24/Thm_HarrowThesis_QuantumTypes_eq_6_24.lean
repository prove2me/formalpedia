-- Prove2me | Theorems.hex_e7.hex_24.Thm_HarrowThesis_QuantumTypes_eq_6_24
-- name    : HarrowThesis.QuantumTypes.eq_6_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:58.059702+00:00
-- url     : https://prove2.me/theorems/e7249d88-12ef-5393-91c1-6d83896a072f
-- title:
--   Eq. (6.24) (corrected: the factor $n$ multiplies the whole exponent $H(r)+\eta(\delta)+\delta\log d$): dimension of the typical subspace
-- statement:
--   Let $r_1\ge\cdots\ge r_d\ge0$ with $\sum_jr_j=1$ ($r=\operatorname{spec}\rho$), $n\ge1$ and $\delta\ge0$. Then
--   $$\operatorname{Tr}\Pi^n_{r,\delta}\le|\mathcal I_{d,n}|\max_{\bar\lambda\in\mathcal B_\delta(r)}\operatorname{Tr}\Pi_\lambda\le(n+d)^{d(d+1)/2}\exp\big(n(H(r)+\eta(\delta)+\delta\log d)\big),$$
--   where $\mathcal B_\delta(r)=\{\bar\lambda:\|\bar\lambda-r\|_1\le\delta\}$, the maximum runs over the $\lambda\in\mathcal I_{d,n}$ with $\bar\lambda\in\mathcal B_\delta(r)$ (and is read as $0$ when there is none, in which case $\Pi^n_{r,\delta}=0$), $\eta$ is the Fannes function of Lemma 1.1 ($\eta(\epsilon)=-\epsilon\log\epsilon$ for $\epsilon\le1/e$, $(\log e)/e$ otherwise), and $\exp$, $\log$ are base 2.
--
--   Differences from the source:
--   - correction: Tr Π^n_{r,δ} ≤ … ≤ (n+d)^{d(d+1)/2} exp(nH(r) + η(δ) + δ log d) → … ≤ (n+d)^{d(d+1)/2} exp(n(H(r) + η(δ) + δ log d)); reason: the printed exponent misses the factor n on η(δ) + δ log d. Counterexample to the printed bound: d = 2, r = (1, 0), δ = 1/2, λ = (3m, m), n = 4m: Tr Π_λ = (2m+1)(C(n,m) − C(n,m−1)), e.g. 117249 at n = 20, exceeds (n+2)³·2^{η(1/2)+1/2} ≈ 2.2·10⁴ (and grows like 2^{0.811n}). The thesis's own derivation (Eqs. (6.19), (6.10): H(λ̄) ≤ H(r) + η(δ) + δ log d, multiplied by n inside exp(nH(λ̄))) gives the corrected form; DISPROOF.md
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
--   - encoding: Tr Π^n_{r,δ} and Tr Π_λ (a real number) → real part of the complex matrix trace; reason: the trace is real (Π_λ and ρ^{⊗n} Hermitian), so the real part is the trace
--   - reading: δ the radius of B_δ(r), range not stated → hypothesis 0 ≤ δ; reason: a radius is nonnegative; δ = 0 is included
--   - encoding: r = spec ρ → r ∈ SpectrumSet d (sorted probability vector); reason: only r enters the statement; the sorted probability vectors are exactly the spectra of d × d density matrices
--   - encoding: max over λ̄ ∈ B_δ(r), undefined when no λ ∈ I_{d,n} has λ̄ ∈ B_δ(r) → real iSup over the finite subtype, which is 0 when the subtype is empty; reason: on a nonempty finite set iSup is the maximum; when empty the left-hand side Tr Π^n_{r,δ} is 0 and both inequalities are the thesis's with max read as 0
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.24), p. 129

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

open QAlgorithms.Schur KWSpectrum.Estimator

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.24), p. 129 (§6.2), corrected (factor `n` on the
whole exponent): let `r₁ ≥ ⋯ ≥ r_d ≥ 0` be a sorted probability vector (`r = spec ρ`), `n ≥ 1`
and `δ ≥ 0`. Then
`Tr Π^n_{r,δ} ≤ |I_{d,n}| max_{λ̄ ∈ B_δ(r)} Tr Π_λ ≤ (n + d)^{d(d+1)/2} exp(n(H(r) + η(δ) + δ log d))`,
with `exp`, `log` base 2, `η` the Fannes function of Lemma 1.1, and the maximum over the
(finite) set of `λ ∈ I_{d,n}` with `‖λ̄ − r‖₁ ≤ δ` (taken as `0` when that set is empty, in which
case `Π^n_{r,δ} = 0`). -/
theorem eq_6_24 {d n : ℕ} (hn : 0 < n) (r : Fin d → ℝ) (hr : r ∈ SpectrumSet d)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (typicalProjector d n r δ).trace.re ≤
        (Fintype.card (Partition d n) : ℝ) *
          ⨆ μ : {μ : Partition d n // l1Dist (youngFrac μ) r ≤ δ}, trProj μ.val ∧
      (Fintype.card (Partition d n) : ℝ) *
          (⨆ μ : {μ : Partition d n // l1Dist (youngFrac μ) r ≤ δ}, trProj μ.val) ≤
        (n + d : ℝ) ^ (d * (d + 1) / 2) *
          (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy r + fannesEta δ + δ * Real.logb 2 d)) := by sorry

end HarrowThesis.QuantumTypes
