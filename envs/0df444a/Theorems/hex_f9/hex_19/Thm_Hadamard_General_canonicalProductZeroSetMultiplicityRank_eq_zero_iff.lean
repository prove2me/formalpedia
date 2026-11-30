-- Prove2me | Theorems.hex_f9.hex_19.Thm_Hadamard_General_canonicalProductZeroSetMultiplicityRank_eq_zero_iff
-- name    : Hadamard.General.canonicalProductZeroSetMultiplicityRank_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:22.202509+00:00
-- url     : https://prove2.me/theorems/f9192681-4de2-5537-be72-aad23211a33a
-- title:
--   General: canonical Product Zero Set Multiplicity Rank eq zero iff
-- statement:
--   **The canonical product vanishes exactly on the zero set.**
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1134-L1181
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/General/Factorization.lean#L1134-L1181

import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_91.hex_fa.Def_Hadamard_OrderOne_QuotientCancellation
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_37.hex_34.Def_Hadamard_ZeroSetMultiplicity
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Definitions.hex_d9.hex_c6.Def_Hadamard_General_Factorization
set_option autoImplicit false
open scoped BigOperators
open Complex Real Filter Topology
open Hadamard
open Hadamard.General

theorem Hadamard.General.canonicalProductZeroSetMultiplicityRank_eq_zero_iff
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z p s = 0 ↔
      ∃ ρ : Z.Zero, s = Z.z ρ := by sorry
