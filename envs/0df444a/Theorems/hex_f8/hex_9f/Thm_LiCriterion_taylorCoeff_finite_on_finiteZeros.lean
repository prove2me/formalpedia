-- Prove2me | Theorems.hex_f8.hex_9f.Thm_LiCriterion_taylorCoeff_finite_on_finiteZeros
-- name    : LiCriterion.taylorCoeff_finite_on_finiteZeros
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:13.052293+00:00
-- url     : https://prove2.me/theorems/f89f54ff-3f3d-4d78-b42c-99923f2899fb
-- title:
--   Li Criterion: taylor Coeff finite on finite Zeros
-- statement:
--   The Li Criterion construction uses the taylor Coeff finite on finite Zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1833-L1853
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/GenusOnePairedSumFormula.lean#L1833-L1853

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion

theorem LiCriterion.taylorCoeff_finite_on_finiteZeros
    (T : Finset NontrivialZero) (n : ℕ) :
    let S : Finset ℂ := T.image (fun ρ => ρ.val)
    let fS := fun s => ∏ c ∈ S, (1 - s/c)
    let φS := fun z => fS (1/(1-z))
    (deriv^[n] (logDeriv φS)) 0 / n.factorial
      = ∑ ρ ∈ S, (1 - (1 - 1/ρ) ^ (-(n+1 : ℤ))) := by sorry
