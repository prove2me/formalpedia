-- Prove2me | Theorems.hex_f8.hex_f7.Thm_LatticeTrotter_theorem_2
-- name    : LatticeTrotter.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:47.433871+00:00
-- url     : https://prove2.me/theorems/f8f74b0e-a8c6-5ece-971c-4bb747c81bd8
-- title:
--   Theorem 2 (corrected: (36) assumes $(c_s-1)A+(d_s-1)B=0$, e.g. $\sum_ja_j=\sum_jb_j=1$): simplified local error representation (34)-(37)
-- statement:
--   Let $H=A+B$ with $A,B$ Hermitian, $\mathscr E(t)=e^{-it(A+B)}$, and let $\mathscr S(t)=\mathscr S_s(t)\cdots\mathscr S_1(t)=(e^{-itb_sB}e^{-ita_sA})\cdots(e^{-itb_1B}e^{-ita_1A})$ be an $s$-stage canonical product formula with real coefficients. Let $c_k=a_1+\dots+a_k$, $d_k=b_1+\dots+b_k$, $P_k=\mathscr S_k\cdots\mathscr S_1$. Then
--   (34) $\mathscr S(t)-\mathscr E(t)=\int_0^t\mathscr E(t-\tau)\mathscr R(\tau)d\tau$ for all real $t$, where $\mathscr R(\tau)=\mathscr S'(\tau)-(-iH)\mathscr S(\tau)$;
--   (35)-(36) if $(c_s-1)A+(d_s-1)B=0$ (in particular if $\sum_ja_j=\sum_jb_j=1$), then $\mathscr R(\tau)=\mathscr S(\tau)\mathscr T(\tau)$ for all $\tau$, with $\mathscr T(\tau)=-i\sum_{k=1}^s\big(P_{k-1}(\tau)^\dagger(c_kA+d_{k-1}B)P_{k-1}(\tau)-P_k(\tau)^\dagger(c_kA+d_{k-1}B)P_k(\tau)\big)$;
--   (37) if $\mathscr S$ has order $p\ge1$ (which forces $(c_s-1)A+(d_s-1)B=0$), then for all $\tau$
--   $\mathscr T(\tau)=\int_0^\tau dv\,\frac{\mathscr T^{(p)}(v)}{(p-1)!}(\tau-v)^{p-1}=p\int_0^1dx\,(1-x)^{p-1}\mathscr T^{(p)}(x\tau)\frac{\tau^p}{p!}$.
--
--   Differences from the source:
--   - correction: Theorem 2 for every s-stage canonical formula (real a_j, b_j) → (35)-(36) under the hypothesis (c_s − 1)A + (d_s − 1)B = 0 (implied by Σ_j a_j = Σ_j b_j = 1); (34) and (37) without it; reason: the derivation uses first-order accuracy (Eq. (26), PDF 12: "S(t) is at least first-order accurate, so Σ_j a_j = Σ_j b_j = 1"); for every canonical formula S†R − T = −i P_s†((c_s − 1)A + (d_s − 1)B)P_s, so (36) holds exactly when (c_s − 1)A + (d_s − 1)B = 0; counterexample: s = 1, a₁ = b₁ = 0 gives S ≡ I and T ≡ 0, so (34)-(35) would give I − e^{−itH} = 0 for H ≠ 0 (planner numerics: residual 1.77 for a = b = 0, 1e−8 for Strang); (34) holds for every formula and order p ≥ 1 already forces the condition, so (37) needs no extra hypothesis; excluded cases: only formulas with (c_s − 1)A + (d_s − 1)B ≠ 0, where (36) is false
--   - generalization: "if S(t) is a pth-order product formula" (order for any H = A + B, Definition 1) → order p for the pair (A, B) only (F.HasOrderFor A B p); reason: the Taylor-remainder clause uses only Theorem 1 for this pair; a pth-order formula has it
--   - encoding: (34) with R(τ) and (35) R(τ) = S(τ)T(τ) → (34) stated with R := S' − (−iH)S (Formula.R, Theorem 1's R) and a separate clause R = S·T; reason: the conjunction of the two clauses is (34)-(35)
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Theorem 2, Supplementary Material p. S6 (PDF 13)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Theorem 2 (simplified local error representation; arXiv:1901.00564v2, Supplementary
Material p. S6, PDF 13), **corrected: (35)-(36) assumes `(c_s − 1)A + (d_s − 1)B = 0`**, which
holds when `Σ_j a_j = Σ_j b_j = 1` (first-order accuracy, used in the derivation, Eq. (26)) and is
exactly the condition under which (36) is true. For Hermitian `A`, `B`, `H = A + B`,
`E(t) = e^{−itH}` and an `s`-stage canonical formula `S`:
(34) `S(t) − E(t) = ∫_0^t E(t − τ) R(τ) dτ` with `R = S' − (−iH)S` (no condition);
(35)-(36) if `(c_s − 1)A + (d_s − 1)B = 0`, then `R(τ) = S(τ) T(τ)` with `T` the operator `Tloc`
of Eq. (36);
(37) if `S` has order `p ≥ 1` (which implies the condition of (35)-(36)), then
`T(τ) = ∫_0^τ T^{(p)}(v) (τ − v)^{p−1}/(p − 1)! dv = p ∫_0^1 (1 − x)^{p−1} T^{(p)}(xτ) τ^p/p! dx`. -/
theorem theorem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (F : Formula) :
    (∀ t : ℝ, F.eval A B t - U (A + B) t =
      ∫ τ in (0 : ℝ)..t, U (A + B) (t - τ) * F.R A B τ) ∧
    ((((F.c F.s - 1 : ℝ) : ℂ) • A + ((F.d F.s - 1 : ℝ) : ℂ) • B = 0) →
      ∀ τ : ℝ, F.R A B τ = F.eval A B τ * F.Tloc A B τ) ∧
    (∀ p : ℕ, 1 ≤ p → F.HasOrderFor A B p → ∀ τ : ℝ,
      F.Tloc A B τ = ∫ v in (0 : ℝ)..τ,
          ((τ - v) ^ (p - 1) / ((p - 1).factorial : ℝ)) • iteratedDeriv p (F.Tloc A B) v ∧
      F.Tloc A B τ = (p : ℝ) • ∫ x in (0 : ℝ)..1,
          ((1 - x) ^ (p - 1) * τ ^ p / (p.factorial : ℝ)) •
            iteratedDeriv p (F.Tloc A B) (x * τ)) := by sorry

end LatticeTrotter
