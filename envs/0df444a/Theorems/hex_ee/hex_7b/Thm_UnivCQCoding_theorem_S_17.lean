-- Prove2me | Theorems.hex_ee.hex_7b.Thm_UnivCQCoding_theorem_S_17
-- name    : UnivCQCoding.theorem_S_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:10.598849+00:00
-- url     : https://prove2.me/theorems/ee7b6718-f8e5-5c20-a7e9-b6cfd8d79f97
-- title:
--   Theorem S.17 — universal permutation-covariant family $\Sigma_{x^n}$ with $\hat T_Y(x^n)\le(n+1)^{|\mathcal X|(d+2)(d-1)/2}\Sigma_{x^n}$
-- statement:
--   **Theorem S.17** (Universal family of operators for the universal decoder). For every block length $n$, every $n$-type $P$ on a finite alphabet $\mathcal X$ and every $d\ge1$, there is a family $\{\Sigma_{x^n}\}_{x^n\in T^n_P}$ of positive definite operators on $(\mathbb C^d)^{\otimes n}$, depending only on $n,P,d$, satisfying the permutation covariance $U_\pi\Sigma_{x^n}U_\pi^\dagger=\Sigma_{\pi(x^n)}$, the normalization
--
--   $$\|\bar\Sigma\|\le1,\qquad\bar\Sigma:=\frac1{|T^n_P|}\sum_{x^n\in T^n_P}\Sigma_{x^n},$$
--
--   and, for every family of positive semidefinite operators $Y=\{Y_x\}_{x\in\mathcal X}$ with $\bar T_Y\neq0$ (in particular every positive definite family),
--
--   $$\hat T_Y(x^n)\le(n+1)^{|\mathcal X|(d+2)(d-1)/2}\,\Sigma_{x^n}\qquad\forall x^n\in T^n_P,$$
--
--   where $\hat T_Y(x^n)=T_Y(x^n)/\|\bar T_Y\|$ (C40), $\le$ is the Loewner order and $\|\cdot\|$ the operator norm.
--
--   Differences from the source:
--   - generalization: every family of positive operators $Y$ ($Y_x>0$ in (C53)) → every positive semidefinite family with $\bar T_Y\neq0$; reason: contains every positive definite family; $\hat T_Y$ is undefined when $\bar T_Y=0$, and the bound passes to the limit $Y+\varepsilon I\to Y$ because the Loewner cone is closed
--   - encoding: $d=\dim H$ → $1\le d$; reason: $\mathrm D(H)$ is nonempty, so the Hilbert space has positive dimension
--   - encoding: $\{\Sigma_{x^n}\}_{x^n\in T^n_P}$ → a function on all strings whose conditions are imposed on $T^n_P$ only; reason: values outside $T^n_P$ are never used
--   - encoding: $U_\pi$, $\pi(x^n)$ → `permOp`, `permString`: $(U_\pi)_{j,j'}=1$ iff $j'=j\circ\pi$, $\pi(x^n)_i=x_{\pi^{-1}(i)}$; reason: the convention with $U_\pi\rho_{x^n}U_\pi^\dagger=\rho_{\pi(x^n)}$, as the paper uses
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Theorem S.17, p. 25

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_db.hex_0f.Def_UnivCQCoding_UniversalDecoder

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Theorem S.17** (Universal family of operators for the universal decoder;
arXiv:2610.01941v1, Theorem S.17, p. 25). There is a family `{Σ_{xⁿ}}_{xⁿ∈T^n_P}` of positive
definite operators depending only on `n, P, d`, satisfying the permutation covariance
`U_π Σ_{xⁿ} U_π^† = Σ_{π(xⁿ)}`, the normalization condition
`‖Σ̄‖ ≤ 1`, `Σ̄ = |T^n_P|⁻¹ ∑_{xⁿ∈T^n_P} Σ_{xⁿ}` (C51), and, for every family of positive
operators `Y = {Yₓ}`,
`T̂_Y(xⁿ) ≤ (n+1)^{|X|(d+2)(d−1)/2} Σ_{xⁿ}` for all `xⁿ ∈ T^n_P` (C52).

For every `n`, every `n`-type `P` on a finite alphabet `X` and every `d ≥ 1`: the family is
chosen before `Y` (no channel appears). `Y` ranges over positive semidefinite families with
`T̄_Y ≠ 0` (so that `T̂_Y = T_Y/‖T̄_Y‖` is defined), which contains every positive definite
family. `≤` is the Loewner order; `‖·‖` the operator norm; `U_π`, `π(xⁿ)` are `permOp`,
`permString`; `(d+2)(d−1)` is even. -/
theorem theorem_S_17 {X : Type*} [Fintype X] [DecidableEq X] (n d : ℕ)
    (hd : 1 ≤ d) (P : X → ℝ) (hP : IsNType n P) :
    ∃ Sg : (Fin n → X) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      (∀ x ∈ typeClass n P, (Sg x).PosDef) ∧
      (∀ π : Equiv.Perm (Fin n), ∀ x ∈ typeClass n P,
        permOp π * Sg x * (permOp π)ᴴ = Sg (permString π x)) ∧
      opNorm (((1 / ((typeClass n P).card : ℝ) : ℝ) : ℂ) • ∑ x ∈ typeClass n P, Sg x) ≤ 1 ∧
      ∀ Y : X → Matrix (Fin d) (Fin d) ℂ, (∀ a, (Y a).PosSemidef) → opTbar n P Y ≠ 0 →
        ∀ x ∈ typeClass n P,
          ((((n + 1 : ℕ) ^ (Fintype.card X * ((d + 2) * (d - 1) / 2)) : ℕ) : ℂ) • Sg x -
            opThat n P Y x).PosSemidef := by sorry

end UnivCQCoding
