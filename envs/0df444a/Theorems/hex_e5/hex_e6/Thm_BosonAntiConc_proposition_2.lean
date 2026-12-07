-- Prove2me | Theorems.hex_e5.hex_e6.Thm_BosonAntiConc_proposition_2
-- name    : BosonAntiConc.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:17.517806+00:00
-- url     : https://prove2.me/theorems/e5e69261-5d6f-5e31-af0b-672122dfedb0
-- title:
--   Proposition 2 — second moment of $f_U(\rho,O)$ over Haar-random interferometers
-- statement:
--   Let $m\ge2$. Let $O\in\mathcal W$ be a particle-number-preserving observable, with Hermitian diagonal blocks $O_k\in W_k$, and $\rho$ an initial state on $m$ modes, with Hermitian diagonal blocks $\rho_k\in W_k$, and let
--   $$f_U(\rho,O)=\mathrm{Tr}\big[\rho\,\varphi(U)^\dagger O\,\varphi(U)\big]=\sum_k\mathrm{Tr}\big[\rho_k\varphi_k(U)^\dagger O_k\varphi_k(U)\big].$$
--   Assume that either the initial state or the observable acts exactly on $n$ photons ($\rho_k=0$ for all $k\ne n$, or $O_k=0$ for all $k\ne n$). Then the second moment over Haar-random interferometers $U\sim U(m)$ is
--   $$\mathbb E_{U\sim U(m)}\big[f_U(\rho,O)^2\big]=\sum_{k=0}^{n}\frac{1}{d_k^{(n)}}\,\big\|P_k^{(n)}(\rho_n)\big\|_2^2\,\big\|P_k^{(n)}(O_n)\big\|_2^2,$$
--   where $P_k^{(n)}$ is the Hilbert–Schmidt projection onto $\lambda_k^{(n)}$, $d_k^{(n)}=\frac{2k+m-1}{m-1}\binom{k+m-2}{k}^2$ its dimension and $\|\cdot\|_2$ the Hilbert–Schmidt norm.
--
--   Applied to $\rho=|S_{\mathrm{cf}}\rangle\langle S_{\mathrm{cf}}|$ and $O=|R\rangle\langle R|$ this gives $\mathbb E[p_U(R)^2]$, the input to Theorem 6.
--
--   **Formalization Note** $\rho$ and $O$ are given by their diagonal blocks; off-diagonal blocks of $\rho$ do not enter $f_U$ because $\varphi(U)$ and $O$ are block diagonal (Eq. (31)). The expectation is the integral against the normalized Haar measure `haarU (Fin m)`.
--
--   Differences from the source:
--   - generalization: ρ an initial state (density operator) → ρ given by arbitrary Hermitian diagonal blocks ρ_k; reason: the identity is homogeneous in ρ and uses neither positivity nor unit trace; density operators are a special case
--   - encoding: ρ, O operators on the Fock space with O ∈ 𝒲 → their diagonal blocks (ρ_k)_k, (O_k)_k; reason: only the diagonal blocks enter f_U (Eq. (31))
--   - encoding: m modes (the decomposition of [23] and d_k^(n) need m ≥ 2) → hypothesis 2 ≤ m; reason: d_k^(n) is undefined at m = 1
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section III A, Proposition 2, p. 8 (Eqs. (30)–(33)); proof in Appendix D, p. 42

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Proposition 2** (arXiv:2604.14323v1, Proposition 2, p. 8). Let `m ≥ 2`. Let `O` be a
photon-number-preserving observable (Hermitian blocks `O_k ∈ W_k`) and `ρ` an initial state
(Hermitian diagonal blocks `ρ_k ∈ W_k`), and assume that either the initial state or the observable
acts exactly on `n` photons. Then the second moment over Haar-random interferometers `U ∼ U(m)` of
the expectation value `f_U(ρ, O) = Tr[ρ φ(U)† O φ(U)]` is
`E_U[f_U(ρ, O)²] = Σ_{k=0}^n ‖P_k^(n)(ρ)‖₂² ‖P_k^(n)(O)‖₂² / d_k^(n)`, with `P_k^(n)` the
Hilbert–Schmidt projection onto `λ_k^(n)` and `d_k^(n)` its dimension (Eq. (12)). -/
theorem proposition_2 (m n : ℕ) (hm : 2 ≤ m) (ρ O : (k : ℕ) → Op m k)
    (hρ : ∀ k, (ρ k).IsHermitian) (hO : ∀ k, (O k).IsHermitian)
    (hn : (∀ k, k ≠ n → ρ k = 0) ∨ (∀ k, k ≠ n → O k = 0)) :
    ∫ U, (fU m (U : Matrix (Fin m) (Fin m) ℂ) ρ O) ^ 2
        ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin m)) =
      ∑ k ∈ Finset.range (n + 1),
        1 / dimIrr m k * hsNorm m n (proj m n k (ρ n)) ^ 2 * hsNorm m n (proj m n k (O n)) ^ 2 := by sorry

end BosonAntiConc
