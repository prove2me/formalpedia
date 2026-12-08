-- Prove2me | Theorems.hex_f7.hex_b7.Thm_SuperaddPerm_lemma_4_11
-- name    : SuperaddPerm.lemma_4_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:57.856582+00:00
-- url     : https://prove2.me/theorems/f7b76432-4aa3-510e-924f-1f3dc308336e
-- title:
--   Lemma 4.11 — upper tail $\Pr\{\|P(U_N)\|>\rho+\beta\}\le\frac{\pi r}{3N}(4D(1+\log s))^8(150K/\beta)^9$ for a positive permutation polynomial
-- statement:
--   Let $U_{1,N},\dots,U_{s,N}$ be the standard representations of independent uniform permutations of $[N]$ ($N\ge1$). Let $P\in M_r\odot\mathbb C[F_s]$ be self-adjoint of degree at most $D$, and assume $P(W)\ge0$ for every unitary tuple $W$. Put $K=\|P\|_{M_r\otimes C^*(F_s)}$ and $\rho=\|P(L)\|$ (172). Then, for every $\beta>0$,
--
--   $$\Pr\{\|P(U_N)\|>\rho+\beta\}\le\frac{\pi r}{3N}\big(4D(1+\log s)\big)^8\Big(\frac{150K}{\beta}\Big)^9.\qquad(173)$$
--
--   Differences from the source:
--   - reading: K = ‖P‖_{M_r ⊗ C*(F_s)}; P(W) ≥ 0 for every unitary tuple W → K = sup ‖P(W)‖ and P(W) ≥ 0 over all unitary s-tuples W on Hilbert spaces in Type; reason: universal property of the full group C*-algebra; cyclic representations of the countable group F_s have separable models, so the supremum is unchanged
--   - encoding: independent uniform permutations σ_{ξ,N} of [N] → the uniform (normalized counting) measure on Θ → S_N, StrongConv.uniformProb; reason: the joint law of independent uniform permutations is the uniform law on S_N^Θ; same probabilities
--   - encoding: log (natural, Section 4.4 numerics) → Real.log / Real.negMulLog; reason: the paper's numerics (H_Bell = 9.5767, 8(1 + log s) < 151) are in nats; same values
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Lemma 4.11, p. 25

import Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Lemma 4.11 (Upper tail for a positive permutation polynomial), arXiv:2608.25961v2, p. 25. Let
`U_{1,N}, …, U_{s,N}` be the standard representations of independent uniform permutations of `[N]`.
Let `P ∈ M_r ⊙ ℂ[F_s]` be self-adjoint of degree at most `D`, and assume `P(W) ≥ 0` for every
unitary tuple `W`. Put `K = ‖P‖_{M_r ⊗ C*(F_s)}` and `ρ = ‖P(L)‖` (172). Then for every `β > 0`,
`Pr{‖P(U_N)‖ > ρ + β} ≤ (πr/(3N)) (4D(1 + log s))^8 (150K/β)^9` (173). -/
theorem lemma_4_11 (s r D : ℕ) (P : GPoly (Fin r) (Fin s)) (hP : P.IsSelfAdjoint)
    (hdeg : P.degree ≤ D) (hpos : P.NonnegOnUnitaries) (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ : 0 < β) :
    StrongConv.uniformProb (fun σ : Fin s → Equiv.Perm (Fin N) =>
        ‖P.eval (Ltuple (Fin s))‖ + β < ‖P.eval (Utuple σ)‖) ≤
      Real.pi * r / (3 * N) * (4 * D * (1 + Real.log s)) ^ 8 * (150 * P.fullNorm / β) ^ 9 := by sorry

end SuperaddPerm
