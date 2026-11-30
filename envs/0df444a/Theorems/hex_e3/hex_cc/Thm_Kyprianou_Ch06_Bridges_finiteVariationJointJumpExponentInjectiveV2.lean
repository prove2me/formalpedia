-- Prove2me | Theorems.hex_e3.hex_cc.Thm_Kyprianou_Ch06_Bridges_finiteVariationJointJumpExponentInjectiveV2
-- name    : Kyprianou.Ch06.Bridges.finiteVariationJointJumpExponentInjectiveV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:35:47.532904+00:00
-- url     : https://prove2.me/theorems/e3cc3096-d0fa-5112-b94a-ec58fd88e56d
-- title:
--   Injectivity of finite-variation joint jump characteristic exponents
-- statement:
--   Continuous exponents vanishing at zero with equal exponentials coincide, by the discrete 2πi ambiguity along every line. Use symmetric second differences and finite weighted Fourier uniqueness to identify the weighted jump measures. Countably many rational directions and frequencies separate all nonzero points; inverse density recovers each restriction and a countable cover recovers the measure.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteVariationJointJumpExponentInjectiveV2 (M N : Measure (NNReal × Real))
    (hM0 : M {(0,0)} = 0) (hN0 : N {(0,0)} = 0)
    (hM : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) M)
    (hN : Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) N)
    (hMi : ∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) M)
    (hNi : ∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) N)
    (heq : ∀ v t : Real,
      Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
        Complex.exp (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N)) :
    M = N := by
  sorry
