-- Prove2me | Theorems.hex_f4.hex_89.Thm_NumberField_Chebotarev_hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
-- name    : NumberField.Chebotarev.hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:59:51.736653+00:00
-- url     : https://prove2.me/theorems/f4893171-450d-56aa-a119-0acb107b7860
-- title:
--   A Frobenius representative above a prime
-- statement:
--   In a finite Galois extension L/K of number fields, if a height-one prime P lies in the Frobenius prime set for the conjugacy class of σ, there is a prime Q over P at which σ is an arithmetic Frobenius element.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/ChebotarevBridge.lean#L56-L73

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge

set_option autoImplicit false

open Filter IsDedekindDomain
open scoped NumberField Topology Pointwise

namespace NumberField.Chebotarev

universe u







/-- A representative of the selected conjugacy class acts as arithmetic Frobenius
at a prime above the chosen prime. The argument is taken from Tau Ceti. -/
theorem hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    (h : P ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) :
    ∃ Q : P.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.1 := by sorry

end NumberField.Chebotarev
