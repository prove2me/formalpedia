-- Prove2me | Theorems.hex_e6.hex_83.Thm_NumberField_Chebotarev_hia_infinite_frobeniusPrimeSet
-- name    : NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:00:51.546432+00:00
-- url     : https://prove2.me/theorems/e683f333-4dfe-5662-9d0c-8da7697235d8
-- title:
--   Infinitude of a Frobenius prime set from density inputs
-- statement:
--   Given the packaged DensityInputs for the number field K, for every Galois number-field extension L/K and conjugacy class C, the Frobenius prime set of C is infinite. This is conditional on the two density inputs.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/ChebotarevBridge.lean#L26-L54

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge

set_option autoImplicit false

open Filter IsDedekindDomain
open scoped NumberField Topology Pointwise

namespace NumberField.Chebotarev

universe u





theorem hia_infinite_frobeniusPrimeSet (K L : Type u) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] [DensityInputs K]
    (C : ConjClasses (L ≃ₐ[K] L)) : (frobeniusPrimeSet K L C).Infinite := by sorry



end NumberField.Chebotarev
