-- Prove2me | Theorems.hex_fb.hex_43.Thm_LiCriterion_liPairedSummand_eq
-- name    : LiCriterion.liPairedSummand_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:48.350706+00:00
-- url     : https://prove2.me/theorems/fb43911b-405b-456d-a173-2add609659af
-- title:
--   Li Criterion: li Paired Summand eq
-- statement:
--   The paired summand written out: `Tₙ(ρ) = (1 - w^{-(n+1)}) + (1 - w^{n+1})` with
--   `w = 1 - 1/ρ`.  The second term is Li's summand at exponent `n+1`; the first is its mirror
--   image under `ρ ↦ 1 - ρ`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L113-L116
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L113-L116

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.liPairedSummand_eq (n : ℕ) (ρ : NontrivialZero) :
    liPairedSummand n ρ =
      (1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1))) + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1)) := by sorry
