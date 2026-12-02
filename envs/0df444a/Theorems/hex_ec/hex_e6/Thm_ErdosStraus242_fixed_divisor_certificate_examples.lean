-- Prove2me | Theorems.hex_ec.hex_e6.Thm_ErdosStraus242_fixed_divisor_certificate_examples
-- name    : ErdosStraus242.fixed_divisor_certificate_examples
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-01T21:08:44.427398+00:00
-- url     : https://prove2.me/theorems/ece695be-5e06-5fa1-b245-5ca6e07f5662
-- title:
--   Fixed-divisor certificate checks for 37 and the entire layer 7 family
-- statement:
--   For 37 the certificate gives the two remaining denominators 16 and 6512 for the chosen denominator 22. Every positive parameter t with n+7=748t yields the distinct Erdős–Straus property for n.
-- source:
--   Ricardo Marangoni Brandão Bueno, The Erdős–Straus equation with a fixed denominator, https://www.academia.edu/176400926/ ; auxiliary for Erdős Problem 242

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242

theorem ErdosStraus242.fixed_divisor_certificate_examples :
    ((814+2)/51 = (16 : ℕ) ∧ (814+331298)/51 = (6512 : ℕ) ∧ ErdosStraus242.IsErdosStraus 37) ∧
    (∀ t n : ℕ, 0 < t → n+7 = 748*t → ErdosStraus242.IsErdosStraus n) := by sorry
