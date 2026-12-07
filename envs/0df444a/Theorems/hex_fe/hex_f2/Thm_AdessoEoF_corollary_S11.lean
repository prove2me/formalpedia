-- Prove2me | Theorems.hex_fe.hex_f2.Thm_AdessoEoF_corollary_S11
-- name    : AdessoEoF.corollary_S11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:16.563302+00:00
-- url     : https://prove2.me/theorems/fef2a8e1-8094-55d9-9504-08abfaf5a3ab
-- title:
--   Corollary S11 — regularized classical correlation and discord are single-copy Gaussian values
-- statement:
--   Under the hypothesis of Corollary S10, for all $n\ge1$,
--
--   $$
--   J(A^n|B^n)_{\rho_{AB}^{\otimes n}}=nJ^G(A|B),\qquad D(A^n|B^n)_{\rho_{AB}^{\otimes n}}=nD^G(A|B),
--   $$
--
--   and the same holds with $A$ and $B$ exchanged. Collective measurements on many copies extract no more classical correlation per copy.
--
--   Differences from the source:
--   - encoding: a Gaussian state: Gaussian characteristic (Wigner) function with first moments $d$ and covariance $V$ → a density matrix with finite photon-number moments of all orders whose every quadrature $\ell^{\mathsf T}R$ has the moments of $N(\ell^{\mathsf T}d,\ell^{\mathsf T}V\ell)$; reason: a state is Gaussian iff all quadrature distributions are normal (restriction of the characteristic function to rays); normal laws are moment-determinate
--   - reading: infimum over all POVMs on $B^n$ → POVMs given by a positive-operator-valued density on a measurable outcome space, acting on all of $B^n$; reason: collective measurements are included; every POVM has such a density
--   - reading: Gaussian measurements including homodyne limits → supremum over general-dyne measurements with pure seeds; reason: as in Corollary S10
--   - encoding: real correlation quantities → differences in the extended reals; reason: all terms are finite for Gaussian states
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Corollary S11, p. 20, Eq. (S131)

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian
import Definitions.hex_f9.hex_fb.Def_AdessoEoF_Discord

namespace AdessoEoF

/-- **Corollary S11 (regularized classical correlation and discord).** arXiv:2608.01909v3,
Corollary S11, p. 20, Eq. (S131). Under the hypothesis of Corollary S10, for all `n ≥ 1`:
`J(Aⁿ|Bⁿ)_{ρ_AB^{⊗n}} = n J^G(A|B)` and `D(Aⁿ|Bⁿ)_{ρ_AB^{⊗n}} = n D^G(A|B)` (collective
measurements on `Bⁿ` allowed), and the same with `A` and `B` exchanged. -/
theorem corollary_S11 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (d : Fin 2 ⊕ Fin 2 → ℝ)
    (V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hρ : IsGaussian2 ρ d V)
    (hν : ∃ μ ∈ sympRoots Ω2 V, ‖μ‖ = 1 / 2) (n : ℕ) (hn : 1 ≤ n) :
    Jcl (tensorPow ρ n) = (n : EReal) * JG ρ ∧
      discordQ (tensorPow ρ n) = (n : EReal) * discordG ρ ∧
      Jcl (tensorPow (swapState ρ) n) = (n : EReal) * JG (swapState ρ) ∧
      discordQ (tensorPow (swapState ρ) n) = (n : EReal) * discordG (swapState ρ) := by sorry

end AdessoEoF
