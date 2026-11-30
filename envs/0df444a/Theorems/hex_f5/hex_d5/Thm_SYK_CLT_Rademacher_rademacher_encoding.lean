-- Prove2me | Theorems.hex_f5.hex_d5.Thm_SYK_CLT_Rademacher_rademacher_encoding
-- name    : SYK.CLT.Rademacher.rademacher_encoding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:44.861211+00:00
-- url     : https://prove2.me/theorems/f5d524d5-aa98-53a0-b83d-6c965578ab84
-- title:
--   Rademacher: rademacher encoding
-- statement:
--   **Exponential moment bound for the Rademacher chaos.**
--   For `q ≥ 4` even there are `c_q > 0` and `C_q < ∞` such that
--   `𝔼_ε[|S_{N,q}|^3 e^{t|S_{N,q}|}] ≤ C_q N^{3q/2}` for every `N` and every
--   `0 ≤ t ≤ c_q N^{-(q-1)}`.
--
--   Here `𝔼_ε` is `radE N`, the uniform average over all `2^N` sign patterns, and
--   `N^{-(q-1)}`, `N^{3q/2}` are real powers (for `N = 0` both sides vanish).
--
--   Proof outline: Newton's identities give `|S_{N,q}| ≤ (q+1)! (|s| + √N)^q` with
--   `s = ∑ ε_x`; this turns `t|S_{N,q}|` into at most `(1 + s²/N)/8`, and the polynomial
--   factor into `N^{3q/2}` times `e^{(1+s²/N)/8}`. One concludes with the sub-Gaussian bound
--   `𝔼 e^{s²/(4N)} ≤ 2e/(1 - e^{-1/2})`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L491-L530
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L491-L530

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher

theorem SYK.CLT.Rademacher.rademacher_encoding (q : ℕ) (hq : 4 ≤ q) (hqe : Even q) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, ∀ t : ℝ, 0 ≤ t →
      t ≤ c * (N : ℝ) ^ (-((q : ℝ) - 1)) →
      radE N (fun ε => |chaos N q ε| ^ 3 * exp (t * |chaos N q ε|)) ≤
        C * (N : ℝ) ^ ((3 * q : ℝ) / 2) := by sorry
