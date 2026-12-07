-- Prove2me | Theorems.hex_ec.hex_06.Thm_BosonicChannelCLT_Main_eq_9
-- name    : BosonicChannelCLT.Main.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:03.095603+00:00
-- url     : https://prove2.me/theorems/ec0608de-4e7f-50f3-a537-cc34d15284aa
-- title:
--   Eq. (9) — symmetric convolution of a linear bosonic channel; no-signalling
-- statement:
--   Let $\mathcal N$ be a linear bosonic channel, $\mathcal N^\dagger(D_z)=f(z)D_{L(z)}$ with $L$ real-linear, and let $n\ge1$.
--
--   1. For every trace-class $T$ and $z\in\mathbb C$,
--   $$\chi_{\mathcal N^{\boxplus n}(T)}(z)=f\!\big(z/\sqrt n\big)^n\,\chi_T(L(z)).$$
--   2. $\mathcal N^{\boxplus n}$ is a linear bosonic channel with the same $L$ and scaling function $f(\cdot/\sqrt n)^n$.
--   3. **No-signalling.** For every beam splitter $U_n$, every tensor power $\mathcal N^{\otimes n}$, every trace-class $T$ and every trace-class $\tau$ of unit trace on modes $2,\dots,n$,
--   $$\operatorname{Tr}_{\neg1}\big[U_n\mathcal N^{\otimes n}(U_n^\dagger(T\otimes\tau)U_n)U_n^\dagger\big]=\mathcal N^{\boxplus n}(T).$$
--
--   This is the computation behind the invariance of Gaussian channels, the additive-noise example and the capacity bound of Corollary 3.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - reading: L a linear transformation of ẑ = (z, z̄) → L : ℂ →ₗ[ℝ] ℂ; reason: a linear map of (z, z̄) is exactly a real-linear map of z
--   - reading: any other unit-trace operator in the other n−1 ports → any trace-class τ with Tr τ = 1; reason: an input of N^{⊗n} must be trace class
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Eq. (9) and the following paragraph, p. 3

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Eq. (9)** (arXiv:2605.16782v1, Eq. (9), p. 3). For a linear channel `N†(D_z) = f(z) D_{L(z)}`
and every `n ≥ 1`: (i) `χ_{N^{⊞n}(T)}(z) = f(z/√n)ⁿ χ_T(L(z))`; (ii) `N^{⊞n}` is a linear channel
with the same `L` and scaling function `f(·/√n)ⁿ`; (iii) no-signalling: replacing the vacuum on
modes `2, …, n` by any trace-class operator `τ` of unit trace does not change the output. -/
theorem eq_9 (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (f : ℂ → ℂ) (L : ℂ →ₗ[ℝ] ℂ)
    (hN : IsLinearChannel N f L) (n : ℕ) (hn : 0 < n) :
    (∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T → ∀ z : ℂ,
        chi (symConv N n T) z = f (z / (Real.sqrt n : ℂ)) ^ n * chi T (L z)) ∧
    IsLinearChannel (symConv N n) (fun z => f (z / (Real.sqrt n : ℂ)) ^ n) L ∧
    (∀ (U : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ)
        (P : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ → Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ),
        IsBeamSplitter n U → IsTensorPower N n P →
        ∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T →
        ∀ τ : Matrix ({j : Fin n // j ≠ ⟨0, hn⟩} → ℕ) ({j : Fin n // j ≠ ⟨0, hn⟩} → ℕ) ℂ,
          IsTraceClass τ → trace τ = 1 →
          ptraceKeep ⟨0, hn⟩ (mmul (mmul U (P (mmul (mmul U.conjTranspose
            (embed ⟨0, hn⟩ T τ)) U))) U.conjTranspose) = symConv N n T) := by sorry

end BosonicChannelCLT.Main
