-- Prove2me | Theorems.hex_1f.hex_02.Thm_EtaHead_jet_etaQuotientProd
-- name    : EtaHead.jet_etaQuotientProd
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-13T08:35:34.496319+00:00
-- url     : https://prove2.me/theorems/1f027427-a5a5-409f-9d32-c0330a7ceab5
-- title:
--   The 2-jet of the truncated eta quotient: for every truncation `N ≥ 2` the
-- statement:
--   The 2-jet of the truncated eta quotient: for every truncation `N ≥ 2` the
--   coefficients in degrees `1` and `2` are `a₁` and `headCoeff a`.
--
--   ```lean
--   theorem EtaHead.jet_etaQuotientProd(a : ℕ → ℤ) {N : ℕ} (hN : 2 ≤ N) :
--       Jet ((etaQuotientProd a N : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) (a 1) (headCoeff a) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Tropical/EtaQuotientHeadCoeff.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Tropical/EtaQuotientHeadCoeff.lean#L280

-- Thm stub generated from Tropical/EtaQuotientHeadCoeff.lean
import Mathlib
import Definitions.hex_c1.hex_16.Def_Tropical_EtaQuotientHeadCoeff

/-!
# The head coefficient of a normalised eta quotient

Let `a : ℕ → ℤ` be finitely supported (all our statements only use `a` on a finite
window, so finiteness is encoded by the truncation parameter `N`) and put

* `bCoeff a m = ∑_{k ∣ m} a k`,
* `etaQuotientProd a N = ∏_{m = 1}^{N} (1 - X^m)^{-bCoeff a m}`  (a unit of `ℤ⟦X⟧`).

If `∑ k · a k = 24` then the eta quotient `η_a = ∏_k η(kτ)^{a k}` satisfies
`η_a = q · ∏_m (1 - q^m)^{b m}`, hence

  `q / η_a = ∏_m (1 - q^m)^{-b m} = ∑_{n ≥ 0} c(n-1) qⁿ`,

so that in the usual "Hauptmodul" indexing `1/η_a = q^{-1} + c(0) + c(1) q + ⋯`
the head coefficient `c(1)` is the coefficient of `q²` in the product.

The main theorem `coeff_two_etaQuotientProd` proves

  `c(1) = a₁(a₁+3)/2 + a₂`,

for every truncation `N ≥ 2` (in particular the value is independent of `N`, which
is exactly the statement that the infinite product is well defined in degree `≤ 2`).

The proof is organised through a small amount of *2-jet* machinery: the group
homomorphism-like calculus of the coefficients in degrees `≤ 2` of units of `ℤ⟦X⟧`
with constant term `1` (`Jet`, `Jet.mul`, `Jet.inv`, `Jet.zpow`).

Further results in this file:

* `coeff_one_etaQuotientProd` : `c(0) = a₁`.
* `constantCoeff_etaQuotientProd` : the product is normalised, `c(-1) = 1`.
* `coeff_two_etaQuotientProd_stable` : the value of `c(1)` does not depend on the
  truncation `N ≥ 2`.

Companion files:

* `Tropical.EtaQuotientHeadStructure` : the Heisenberg cocycle `headCoeff_add`,
  the divisor regrouping `eta_regrouping_jet`, the Diophantine characterisation
  `pure_headCoeff_iff_sq`, surjectivity `headCoeff_surjective`, and the classical
  value `324` for `1/Δ` (`coeff_two_delta`).
* `Tropical.EtaQuotientSecondCoeff` : the 3-jet calculus and the closed form for
  `c(2)`.
* `Tropical.EtaQuotientStability` : all coefficients stabilise in the truncation.
-/

open EtaHead

open PowerSeries Finset

/-! ## Triangular numbers on `ℤ` -/






/-! ## 2-jets of power series -/













/-! ## The basic units `1 - X^m` -/








/-! ## Divisor sums and the eta quotient product -/

theorem EtaHead.jet_etaQuotientProd(a : ℕ → ℤ) {N : ℕ} (hN : 2 ≤ N) :
    Jet ((etaQuotientProd a N : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) (a 1) (headCoeff a) := by sorry
