-- Prove2me | Theorems.hex_e4.hex_f5.Thm_FermiLindbladLearn_theorem_7_2
-- name    : FermiLindbladLearn.theorem_7_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:26.675594+00:00
-- url     : https://prove2.me/theorems/e4f5aec5-4452-51ca-bf34-ab7b9366323c
-- title:
--   Theorem 7.2 — all-to-all structure learning with ancillary modes: $\|\hat x-x\|_{\mathrm{loc},1}\le\varepsilon$, $\deg(\hat x)=\mathcal O_k(d)$
-- statement:
--   Let $\mathcal L\in\mathbb L_k$ have a local decomposition of strength at most the supplied bound $\bar\alpha>0$. Fix $0<\varepsilon\le\bar\alpha$, $\delta\in(0,1)$ and a supplied bound $d\ge1$, and suppose (78) holds with $b\le\varepsilon/(4\cdot4^k)$. Under the idle-ancilla and pair-operation access of Proposition D.2 there is a nonadaptive protocol returning real $\hat h$ and Hermitian $\hat G$ such that, with probability at least $1-\delta$, $\|\hat x-x\|_{\mathrm{loc},1}\le\varepsilon$ and $\deg(\hat x)=\mathcal O_k(d)$ (83). Neither an interaction graph nor nonzero coefficient locations are supplied. The protocol uses $m$ idle ancillary modes and $N\le C_k\bar\alpha^2d^2m^{\lfloor k/2\rfloor}\varepsilon^{-2}\log(2m/\delta)(1+\log(1+d\bar\alpha/\varepsilon))^{C_k}$ samples (84) at polylogarithmically many times in $[0,(4k\bar\alpha)^{-1}]$, with no control during evolution; its total evolution time obeys $T_{\mathrm{evol}}\le N/(4k\bar\alpha)$. Once the restricted coefficients are estimated, thresholding and inversion cost $\mathcal O_k(m^k)$ arithmetic operations.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+d\bar\alpha/\varepsilon))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - reading: the idle-ancilla and pair-operation access of Proposition D.2 ($m$ idle ancillary modes, vertical input pairs, two-mode even measurements) → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `AncSetting m`; reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - reading: polylogarithmically many times → at most $C_k(1+\log(1+d\bar\alpha/\varepsilon))^{C_k}$ distinct times; reason: polylogarithmic in the accuracy ratio, with the theorem's constant
--   - reading: thresholding and inversion cost $\mathcal O_k(m^k)$ arithmetic operations once the restricted coefficients are estimated → the output is $\mathrm{Re}/\mathrm{Herm}(\Psi T^{-1}\tilde y)$ (Lemma 7.1) of estimated restricted coefficients, and that map is computed by a straight-line real-RAM program of at most $C_km^k$ instructions (fixed register layouts); reason: declared unit-cost real-RAM model; the paper names no machine
--   - encoding: supplied bound $d\ge1$ → $d\in\mathbb N$, $d\ge1$; reason: a coefficient degree is an integer; a real bound $d$ can be replaced by $\lfloor d\rfloor$, which only strengthens the conclusion
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Theorem 7.2, p. 27

import Mathlib
import Definitions.hex_dd.hex_f8.Def_FermiLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 7.2 (All-to-all structure learning with ancillary modes), arXiv:2610.00448v1, p. 27.
Fix `k ≥ 1`. There is `C_k` such that for every `m ≥ 1`, supplied `ᾱ > 0`, `0 < ε ≤ ᾱ`,
`δ ∈ (0,1)` and supplied degree bound `d ≥ 1` there is a nonadaptive protocol with the idle-ancilla
and pair-operation access of Proposition D.2 (`m` idle ancillary modes, vertical input pairs,
two-mode even measurements, one uninterrupted evolution per sample, no control) using
`N ≤ C_k ᾱ² d² m^{⌊k/2⌋} ε^{−2} log(2m/δ) (1 + log(1 + dᾱ/ε))^{C_k}` samples (84) at
`≤ C_k (1 + log(1 + dᾱ/ε))^{C_k}` (polylogarithmically many) distinct times in `[0, (4kᾱ)^{−1}]`
(so `T_evol ≤ N/(4kᾱ)`), returning real `ĥ` and Hermitian `Ĝ`, such that for every `L ∈ L_k`
with a decomposition of strength at most `ᾱ` whose coefficients satisfy the approximate
coefficient-degree condition (78) with `b ≤ ε/(4·4^k)` (neither a graph nor coefficient locations
are supplied), with probability at least `1 − δ`, `‖x̂ − x‖_{loc,1} ≤ ε` and `deg(x̂) ≤ C_k d` (83).
Its output is the thresholding and inversion of Lemma 7.1 applied to the estimated restricted
coefficients, which costs at most `C_k m^k` arithmetic operations (declared unit-cost real-RAM
straight-line model). -/
theorem theorem_7_2 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ abar ε δ : ℝ, 0 < abar → 0 < ε → ε ≤ abar →
      0 < δ → δ < 1 → ∀ d : ℕ, 1 ≤ d →
      ∃ P : Protocol (m + m) (CoeffArray m), P.Uses (AncSetting m) ∧
        P.TimesIn (4 * k * abar)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (d : ℝ) ^ 2 * (m : ℝ) ^ (k / 2) / ε ^ 2 *
          Real.log (2 * m / δ) * (1 + Real.log (1 + d * abar / ε)) ^ C ∧
        (P.numTimes : ℝ) ≤ C * (1 + Real.log (1 + d * abar / ε)) ^ C ∧
        P.TotalTimeLE (P.N / (4 * k * abar)) ∧
        (∀ ρ, (∀ A, ((P.output ρ).1 A).im = 0) ∧
          ∀ A B, (P.output ρ).2 B A = star ((P.output ρ).2 A B)) ∧
        (∀ D : Decomp m, IsWitness k D → StrengthLE D abar →
          ∀ b : ℝ, b ≤ ε / (4 * 4 ^ k) → ApproxDeg k d b (coeffs (gen D)) →
            1 - δ ≤ succProb P (ext m (gen D)) (fun x =>
              locNorm k (x - coeffs (gen D)) ≤ ε ∧ (cdeg k x : ℝ) ≤ C * d)) ∧
        ∃ (ν : ℝ) (yest : P.Record → (Lab m → Lab m → ℂ)), 0 < ν ∧
          (∀ ρ, P.output ρ = realHerm (thrInvert k ν (yest ρ))) ∧
          SLPComputes (encChi (m := m)) decCoeff (CoeffClose k 0)
            (fun y : Lab m → Lab m → ℂ => realHerm (thrInvert k ν y))
            (C * (m : ℝ) ^ k) := by sorry

end FermiLindbladLearn
