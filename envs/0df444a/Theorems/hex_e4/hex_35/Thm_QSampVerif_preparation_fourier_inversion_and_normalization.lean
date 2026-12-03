-- Prove2me | Theorems.hex_e4.hex_35.Thm_QSampVerif_preparation_fourier_inversion_and_normalization
-- name    : QSampVerif.preparation_fourier_inversion_and_normalization
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-02T19:25:41.773154+00:00
-- url     : https://prove2.me/theorems/e43559a2-e3b1-55fd-b3ad-f0211314dd87
-- title:
--   Fourier expansion and normalization for preparation instruments
-- statement:
--   For a finite abelian group of preparation descriptions, take the normalized Fourier transform of each Kraus operator as a function of the description. Character inversion reconstructs each original branch. The sum of the reference masses over characters and Kraus records is the uniform average of the original reference masses, hence is at most one if that average is at most one. For the paper, the group is $(\mathbb{Z}/8\mathbb{Z})^e \times (\mathbb{Z}/2\mathbb{Z})^z$.
-- source:
--   Chung, Cojocaru, Lee, and Lin, Classical Verification of Quantum Sampling with Negligible Error, Section 13, Fourier expansion and normalization.

import Definitions.hex_b8.hex_61.Def_QSampVerif_refMass
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

set_option autoImplicit false

namespace QSampVerif

theorem preparation_fourier_inversion_and_normalization
    {G A B S : Type*} [AddCommGroup G] [Fintype G] [Fintype A] [Fintype B] [Fintype S]
    (K : S → G → Matrix B A ℂ) (Ω : Matrix A A ℂ)
    (hBound : (Fintype.card G : ℝ)⁻¹ * (∑ x, ∑ s, refMass Ω (K s x)) ≤ 1) :
    let coeff (s : S) (χ : AddChar G ℂ) :=
      ∑ x, ((Fintype.card G : ℂ)⁻¹ * star (χ x)) • K s x
    (∀ s x, K s x = ∑ χ : AddChar G ℂ, χ x • coeff s χ) ∧
      (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (coeff s χ)) =
        (Fintype.card G : ℝ)⁻¹ * (∑ x, ∑ s, refMass Ω (K s x)) ∧
      (∑ s, ∑ χ : AddChar G ℂ, refMass Ω (coeff s χ)) ≤ 1 := by sorry

end QSampVerif
