-- Prove2me | Theorems.hex_f3.hex_aa.Thm_FermiLindbladLearn_proposition_F_3
-- name    : FermiLindbladLearn.proposition_F_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:06.912016+00:00
-- url     : https://prove2.me/theorems/f3aa9d4b-e2aa-5fda-b0d2-9372090ba63a
-- title:
--   Proposition F.3 — robust derivative recovery from even CAR curves on a Chebyshev grid
-- statement:
--   Fix $k$, a support bound $s$ and a corruption fraction $\beta\in[0,1/2)$. There are constants $c_\beta,C_\beta\ge1$ and $A$ (depending only on $k,s,\beta$) such that for every $\bar\alpha>0$ and $0<\varepsilon_L\le\bar\alpha$, with $T=(4k\bar\alpha)^{-1}$, one can choose a degree $\ell\le A(1+\log(1+1/(T\varepsilon_L)))$, the Chebyshev partition of $[0,T]$ with endpoints $T(1+\cos(\pi j/J))/2$, $J=\lceil c_\beta\ell\rceil$, $\lceil\log(\ell+1)\rceil$ fixed interior times in each interval common to all curves, and a robust regression map returning polynomials $\hat p$ of degree at most $\ell$, such that for every generator $\mathcal L\in\mathbb L_k$ with $\alpha(\{\mathcal L_e\})\le\bar\alpha$ (or its fermionic extension by idle modes), every curve $f_{X,Y}(t)=D^{-1}\mathrm{tr}[Ye^{t\mathcal L}(X)]$ with even Hermitian Majorana monomials $X,Y$ supported on at most $s$ modes, and all data in which, in each interval, at most a $\beta$ fraction of the values is arbitrarily corrupted and all others have error at most $\varepsilon_M\le T\varepsilon_L/(4C_\beta\ell^2)$ (124), the regression output satisfies $|\hat p'(0)-f'_{X,Y}(0)|\le\varepsilon_L$, simultaneously for all curves.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $X,Y$ supported on $\mathcal O_k(1)$ modes; $\ell=\mathcal O_{k,\beta}(\cdot)$ → $X,Y$ supported on at most $s$ modes, with the constants $c_\beta,C_\beta,A$ depending only on $(k,s,\beta)$; reason: the brief's declared reading of the printed support bound
--   - reading: one can choose ... robust polynomial regression returns $\hat p_{X,Y}$ → existence of the interior times and of one deterministic regression map from grid values to polynomials of degree at most $\ell$, applied to each curve; reason: one can choose is existential; the regression is a fixed map of the data
--   - encoding: fixed interior times in each interval → times strictly between consecutive Chebyshev endpoints; reason: interior means strictly inside
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition F.3, p. 46

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Proposition F.3 (Robust derivative recovery from even CAR curves), arXiv:2610.00448v1,
pp. 46–47. Fix `k`, a support bound `s` (the printed "supported on `𝒪_k(1)` modes") and a
corruption fraction `β ∈ [0, 1/2)`. There are constants `c_β, C_β ≥ 1` and `A` (depending only on
`k, s, β`) such that for every `ᾱ > 0` and `0 < ε_L ≤ ᾱ`, with `T = (4kᾱ)^{−1}`, one can choose a
degree `ℓ ≤ A(1 + log(1 + 1/(Tε_L)))`, the Chebyshev partition of `[0, T]` with endpoints
`T(1 + cos(πj/J))/2`, `0 ≤ j ≤ J`, `J = ⌈c_β ℓ⌉`, `⌈log(ℓ+1)⌉` interior times in each interval
(common to all curves), and a regression map returning polynomials `p̂` of degree `≤ ℓ`, such that
for every generator `L ∈ L_k` with `α({L_e}) ≤ ᾱ` (or its fermionic extension by `n` idle modes),
every curve `f_{X,Y}(t) = D^{−1} tr[Y e^{tL}(X)]` with even Hermitian Majorana monomials `X, Y`
supported on at most `s` modes, and all data in which, in each interval, at most a `β` fraction
of the values is arbitrary and all others are within `ε_M ≤ Tε_L/(4C_β ℓ²)` (124) of the curve,
`|p̂'(0) − f'_{X,Y}(0)| ≤ ε_L` (simultaneously for all curves). -/
theorem proposition_F_3 (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < 1 / 2) :
    ∃ cβ Cβ Acon : ℝ, 1 ≤ cβ ∧ 1 ≤ Cβ ∧ 0 < Acon ∧
    ∀ abar εL : ℝ, 0 < abar → 0 < εL → εL ≤ abar →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧
        (ℓ : ℝ) ≤ Acon * (1 + Real.log (1 + 1 / ((4 * k * abar)⁻¹ * εL))) ∧
      ∃ τs : Fin ⌈cβ * ℓ⌉₊ → Fin ⌈Real.log (ℓ + 1)⌉₊ → ℝ,
        (∀ j i, (4 * k * abar)⁻¹ * (1 + Real.cos (Real.pi * (j.val + 1) / ⌈cβ * ℓ⌉₊)) / 2 < τs j i ∧
          τs j i < (4 * k * abar)⁻¹ * (1 + Real.cos (Real.pi * j.val / ⌈cβ * ℓ⌉₊)) / 2) ∧
      ∃ est : (Fin ⌈cβ * ℓ⌉₊ → Fin ⌈Real.log (ℓ + 1)⌉₊ → ℝ) → Polynomial ℝ,
        (∀ v, (est v).natDegree ≤ ℓ) ∧
        ∀ (m n : ℕ) (D : Decomp m), IsWitness k D → StrengthLE D abar →
        ∀ (σX σY : ℂ) (AX AY : Lab (m + n)), (σX = 1 ∨ σX = -1) → (σY = 1 ∨ σY = -1) →
          par AX = 0 → par AY = 0 → (suppF AX).card ≤ s → (suppF AY).card ≤ s →
        ∀ (εM : ℝ), 0 ≤ εM → εM ≤ (4 * k * abar)⁻¹ * εL / (4 * Cβ * ℓ ^ 2) →
        let f : ℝ → ℝ := fun t => (((2 : ℂ) ^ (m + n))⁻¹ *
          ((σY • Gam (m + n) AY) * app (evolution (ext n (gen D)) t) (σX • Gam (m + n) AX)).trace).re
        ∀ v : Fin ⌈cβ * ℓ⌉₊ → Fin ⌈Real.log (ℓ + 1)⌉₊ → ℝ,
          (∀ j, (((Finset.univ.filter (fun i => εM < |v j i - f (τs j i)|)).card : ℕ) : ℝ) ≤
            β * ⌈Real.log (ℓ + 1)⌉₊) →
          |(est v).derivative.eval 0 - deriv f 0| ≤ εL := by sorry

end FermiLindbladLearn
