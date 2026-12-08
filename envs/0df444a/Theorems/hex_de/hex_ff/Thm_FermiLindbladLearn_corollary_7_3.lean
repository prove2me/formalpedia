-- Prove2me | Theorems.hex_de.hex_ff.Thm_FermiLindbladLearn_corollary_7_3
-- name    : FermiLindbladLearn.corollary_7_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:12.960769+00:00
-- url     : https://prove2.me/theorems/deff8d93-f113-502a-a5bc-8cc7e048c9ca
-- title:
--   Corollary 7.3 — physical reconstruction: valid $\hat{\mathcal L}=\mathcal L_{\hat H,\hat G}\in\mathbb L_k$ with $\|\hat x-x\|_{\mathrm{loc},1}\le3\varepsilon$
-- statement:
--   Under the assumptions of Theorem 7.2, there is a protocol, with the same ancillary access and evolution times and $N\le C_k\bar\alpha^2d^2m^{\lfloor k/2\rfloor}\varepsilon^{-2}\log(2m/\delta)(1+\log(1+d\bar\alpha/\varepsilon))^{C_k}$ samples, returning a valid generator $\hat{\mathcal L}=\mathcal L_{\hat H,\hat G}\in\mathbb L_k$ whose coefficients $\hat x=(\hat h,\hat G)$ satisfy $\|\hat x-x\|_{\mathrm{loc},1}\le3\varepsilon$ with probability at least $1-\delta$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+d\bar\alpha/\varepsilon))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - reading: the ancillary access of Theorem 7.2 → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `AncSetting m`; reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - encoding: returns a valid generator $\hat{\mathcal L}=\mathcal L_{\hat H,\hat G}$ with coefficients $\hat x$ → returns $\hat x$ with `InLk k (genHG x̂)`; reason: the generator is determined by its coefficient array
--   - encoding: supplied bound $d\ge1$ → $d\in\mathbb N$, $d\ge1$; reason: as in Theorem 7.2
--   - reading: the fit may increase the coefficient degree → no degree clause; reason: a remark, not a claim
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 7.3, p. 28

import Mathlib
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 7.3 (Physical reconstruction in local coefficient norm), arXiv:2610.00448v1, p. 28.
Under the assumptions of Theorem 7.2, there is a protocol with the same ancillary access and
evolution times and `N ≤ C_k ᾱ² d² m^{⌊k/2⌋} ε^{−2} log(2m/δ)(1 + log(1 + dᾱ/ε))^{C_k}` samples
returning a valid generator `L̂ = L_{Ĥ,Ĝ} ∈ L_k` whose coefficients `x̂ = (ĥ, Ĝ)` satisfy, with
probability at least `1 − δ`, `‖x̂ − x‖_{loc,1} ≤ 3ε`. -/
theorem corollary_7_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ abar ε δ : ℝ, 0 < abar → 0 < ε → ε ≤ abar →
      0 < δ → δ < 1 → ∀ d : ℕ, 1 ≤ d →
      ∃ P : Protocol (m + m) (CoeffArray m), P.Uses (AncSetting m) ∧
        P.TimesIn (4 * k * abar)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (d : ℝ) ^ 2 * (m : ℝ) ^ (k / 2) / ε ^ 2 *
          Real.log (2 * m / δ) * (1 + Real.log (1 + d * abar / ε)) ^ C ∧
        ∀ D : Decomp m, IsWitness k D → StrengthLE D abar →
          ∀ b : ℝ, b ≤ ε / (4 * 4 ^ k) → ApproxDeg k d b (coeffs (gen D)) →
            1 - δ ≤ succProb P (ext m (gen D)) (fun x =>
              InLk k (genHG x) ∧ locNorm k (x - coeffs (gen D)) ≤ 3 * ε) := by sorry

end FermiLindbladLearn
