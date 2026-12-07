-- Prove2me | Theorems.hex_f1.hex_61.Thm_Kyprianou_Ch10_Round9_immigration_phi_zero
-- name    : Kyprianou.Ch10.Round9.immigration_phi_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T14:32:34.317654+00:00
-- url     : https://prove2.me/theorems/f1617dcb-fc4f-53f8-8058-07a0b9034b1d
-- title:
--   The complete immigration mechanism vanishes at the zero parameter
-- statement:
--   The complete subordinator immigration mechanism phi(theta) = d theta + integral (1 - exp (-theta z)) nu(dz) vanishes at theta = 0 for every immigration parameter set. This is the consistency condition that the immigration clause of Lemma 10.13 needs: the conditioned CSBP cumulant u (t, 0) is zero, and the CBI semigroup identity of HasCBILaplace must reproduce total mass one at the zero parameter.
-- source:
--   Kyprianou (2006), Chapter 10; round nine ingredient for the untouched original obligations

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The complete immigration mechanism vanishes at the zero parameter. -/

theorem Kyprianou.Ch10.Round9.immigration_phi_zero :
    ∀ (B : Kyprianou.Ch10.Immigration.Parameters),
      Kyprianou.Ch10.Immigration.phi B 0 = 0 := by
  sorry
