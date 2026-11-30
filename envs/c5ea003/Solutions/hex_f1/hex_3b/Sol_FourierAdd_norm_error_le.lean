-- Prove2me | solution 1 for FourierAdd.norm_error_le
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-08T23:04:08.019867+00:00
-- url     : https://prove2.me/submissions/0fb3f860-c18b-4de3-a240-22a89c8b3536

-- Sol generated from Shared/FourierAdditive.lean
import Mathlib
import Definitions.hex_3b.hex_66.Def_Shared_FourierAdditive
import Definitions.hex_17.hex_10.Def_Shared_FourierFiniteAbelian
import Theorems.hex_a9.hex_44.Thm_FourierFA_parseval_norm
/-
# A Fourier-analytic sumset theorem on finite abelian groups

Building on `Catalog.Shared.FourierFiniteAbelian`, this file uses the convolution theorem,
Fourier inversion, Parseval's identity and Cauchy–Schwarz to count representations
`c = a + b` with `a ∈ A`, `b ∈ B` in a finite abelian group `G`.

Main results:

* `FourierAdd.conv_indF` : the convolution of two indicators counts representations.
* `FourierAdd.card_mul_rep_eq` : the Fourier counting formula
  `|G| * r_{A,B}(c) = ∑_ψ ψ(c) · 1̂_A(ψ) · 1̂_B(ψ)`.
* `FourierAdd.norm_error_lt` : the nonprincipal characters contribute strictly less than
  `|A| * |B|` when `(|G| - |A|)(|G| - |B|) < |A||B|`.
* `FourierAdd.exists_add_eq` : consequently `A + B = G`.  The hypothesis turns out to be
  *equivalent* to the pigeonhole bound `|A| + |B| > |G|` (see `cardCondition_iff`), so the
  Fourier/Cauchy–Schwarz route reproduces exactly the pigeonhole threshold — Cauchy–Schwarz is
  tight here.
* `FourierAdd.exists_add_eq_of_card_add_card_gt` : the classical pigeonhole corollary.
* `FourierAdd.cardCondition_iff` : the Cauchy–Schwarz hypothesis is *exactly equivalent* to
  `|A| + |B| > |G|`; so the Fourier route recovers, and does not beat, the pigeonhole threshold.
* `FourierAdd.energy_identity` : the exact Plancherel/additive-energy identity
  `|G| * ∑_c r(c)² = (|A||B|)² + ∑_{ψ ≠ 0} |1̂_A(ψ)|² |1̂_B(ψ)|²`.
* `FourierAdd.card_support_rep_ge` : the resulting quantitative covering bound
  `|{c : r(c) > 0}| ≥ |G| (|A||B|)² / ((|A||B|)² + E)`.
-/


open Finset ComplexConjugate FourierFA

open FourierAdd

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]




/-- The Fourier coefficient of an indicator at the trivial character is the cardinality. -/
@[simp] theorem dft_indF_zero (A : Finset G) : dft (indF A) 0 = (A.card : ℂ) := by
  rw [dft]
  have h : ∀ x : G, conj ((0 : AddChar G ℂ) x) * indF A x
      = if x ∈ A then (1 : ℂ) else 0 := by
    intro x
    simp [indF]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Parseval's identity for an indicator function. -/
theorem parseval_indF (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖dft (indF A) ψ‖ ^ 2 = (Fintype.card G : ℝ) * (A.card : ℝ) := by
  rw [parseval_norm]
  congr 1
  have h : ∀ x : G, ‖indF A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [indF, hx]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The sum of `‖1̂_A‖²` over the *nonprincipal* characters. -/
theorem sum_erase_norm_sq (A : Finset G) :
    ∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0, ‖dft (indF A) ψ‖ ^ 2
      = (Fintype.card G : ℝ) * (A.card : ℝ) - (A.card : ℝ) ^ 2 := by
  have h := parseval_indF A
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at h
  rw [dft_indF_zero] at h
  have h0 : ‖(A.card : ℂ)‖ ^ 2 = (A.card : ℝ) ^ 2 := by
    rw [Complex.norm_natCast]
  rw [h0] at h
  linarith












open FourierAdd in
theorem solution(A B : Finset G) (c : G) :
    ‖∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
        ψ c * (dft (indF A) ψ * dft (indF B) ψ)‖ ^ 2
      ≤ ((Fintype.card G : ℝ) * A.card - (A.card : ℝ) ^ 2)
        * ((Fintype.card G : ℝ) * B.card - (B.card : ℝ) ^ 2) := by
  set s := (Finset.univ : Finset (AddChar G ℂ)).erase 0 with hs
  have h1 : ‖∑ ψ ∈ s, ψ c * (dft (indF A) ψ * dft (indF B) ψ)‖
      ≤ ∑ ψ ∈ s, ‖dft (indF A) ψ‖ * ‖dft (indF B) ψ‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [norm_mul, norm_mul, AddChar.norm_apply, one_mul]
  have h2 : (∑ ψ ∈ s, ‖dft (indF A) ψ‖ * ‖dft (indF B) ψ‖) ^ 2
      ≤ (∑ ψ ∈ s, ‖dft (indF A) ψ‖ ^ 2) * ∑ ψ ∈ s, ‖dft (indF B) ψ‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s _ _
  have h3 : ‖∑ ψ ∈ s, ψ c * (dft (indF A) ψ * dft (indF B) ψ)‖ ^ 2
      ≤ (∑ ψ ∈ s, ‖dft (indF A) ψ‖ * ‖dft (indF B) ψ‖) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ ψ ∈ s, ‖dft (indF A) ψ‖ * ‖dft (indF B) ψ‖ :=
      Finset.sum_nonneg fun ψ _ => by positivity
    nlinarith [norm_nonneg (∑ ψ ∈ s, ψ c * (dft (indF A) ψ * dft (indF B) ψ)), h1, hnn]
  rw [sum_erase_norm_sq A, sum_erase_norm_sq B] at h2
  linarith
