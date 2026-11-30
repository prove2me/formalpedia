-- Prove2me | Theorems.hex_fc.hex_ae.Thm_XiZeros_xi_zeros_are_nontrivial_zeros
-- name    : XiZeros.xi_zeros_are_nontrivial_zeros
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:04.32941+00:00
-- url     : https://prove2.me/theorems/fcae8794-f0ef-49f4-8cb1-4af26cef93f3
-- title:
--   Xi Zeros: xi zeros are nontrivial zeros
-- statement:
--   AXIOM 1: Zeros of ξ are exactly nontrivial zeros of ζ
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L125-L195
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L125-L195

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros

theorem XiZeros.xi_zeros_are_nontrivial_zeros :
    ∀ s : ℂ, riemannXi s = 0 ↔ ∃ ρ : NontrivialZero, s = ρ.val := by sorry
