-- Prove2me | Theorems.hex_e9.hex_5b.Thm_AlMaktryGunay2026_lemma_4_9
-- name    : AlMaktryGunay2026.lemma_4_9
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:37.09549+00:00
-- url     : https://prove2.me/theorems/e95b16da-d247-5310-9faa-311e46c8fd6c
-- title:
--   Lemma 4.9: Hermite interpolation of degree < 2q and the count q!(q-1)^q
-- statement:
--   Over a finite field with q elements, for any two functions F1, F2 on F there is a unique polynomial f of degree less than 2q with f = F1 and f' = F2 pointwise; consequently exactly q!(q-1)^q polynomials of degree less than 2q permute F and have a nowhere vanishing derivative.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Lemma 4.9

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem lemma_4_9 (F : Type*) [Field F] [Fintype F] :
    (∀ F₁ F₂ : F → F, ∃! f : F[X], f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ) ∧
      (∀ r, f.eval r = F₁ r) ∧ ∀ r, f.derivative.eval r = F₂ r) ∧
    Nat.card {f : F[X] // f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ) ∧
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0} =
      (Fintype.card F).factorial * (Fintype.card F - 1) ^ Fintype.card F := by
  sorry

end AlMaktryGunay2026
