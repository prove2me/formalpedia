-- Prove2me | Theorems.hex_e8.hex_69.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceGaloisWInfinity_fundamental_identity_relativeDegree
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWInfinity_fundamental_identity_relativeDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T21:00:25.009213+00:00
-- url     : https://prove2.me/theorems/e8698a45-2f97-4abb-b818-85f3e64a7e48
-- title:
--   F256 Garcia Stichtenoth: source Galois WInfinity fundamental identity relative Degree
-- statement:
--   The infinity-fibre fundamental identity in terms of the pinned relative
--   degree.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/SourceGaloisWFibres.lean#L485-L494
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Towers/SourceGaloisWFibres.lean#L485-L494

import Definitions.hex_11.hex_8f.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisSelectedPlaces
import Definitions.hex_2f.hex_e3.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWClosurePlaces
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Definitions.hex_b5.hex_1c.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWFibres
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingBaseModule
attribute [local instance 2000] sourceGaloisWPlaceValuationRingBaseModule
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingBaseFaithfulSMul
attribute [local instance 2000] sourceGaloisWPlaceValuationRingBaseFaithfulSMul
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureAlgebra
attribute [local instance 3000] sourceGaloisWClosureFieldClosureAlgebra
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureSMul
attribute [local instance 3000] sourceGaloisWClosureFieldClosureSMul
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureModule
attribute [local instance 3000] sourceGaloisWClosureFieldClosureModule
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureFree
attribute [local instance 3000] sourceGaloisWClosureFieldClosureFree
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldBaseFree
attribute [local instance 3000] sourceGaloisWClosureFieldBaseFree
attribute [local instance 3000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureFaithfulSMul
attribute [local instance 3000] sourceGaloisWClosureFieldClosureFaithfulSMul
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureScalarTower
attribute [local instance] sourceGaloisWClosureFieldClosureScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureTorsionFree
attribute [local instance] sourceGaloisWClosureFieldClosureTorsionFree
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureFiniteDimensional
attribute [local instance] sourceGaloisWClosureFieldClosureFiniteDimensional
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWClosureFieldClosureIsGalois
attribute [local instance] sourceGaloisWClosureFieldClosureIsGalois
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingClosureAlgebra
attribute [local instance 2000] sourceGaloisWPlaceValuationRingClosureAlgebra
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingClosureSMul
attribute [local instance 2000] sourceGaloisWPlaceValuationRingClosureSMul
attribute [local instance 2000] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceValuationRingClosureModule
attribute [local instance 2000] sourceGaloisWPlaceValuationRingClosureModule
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceBaseScalarTower
attribute [local instance] sourceGaloisWPlaceBaseScalarTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureFractionTower
attribute [local instance] sourceGaloisWPlaceIntegralClosureFractionTower
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWRelativeGalFinite
attribute [local instance] sourceGaloisWRelativeGalFinite
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureTorsionFree
attribute [local instance] sourceGaloisWPlaceIntegralClosureTorsionFree
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureFaithfulSMul
attribute [local instance] sourceGaloisWPlaceIntegralClosureFaithfulSMul
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureFinite
attribute [local instance] sourceGaloisWPlaceIntegralClosureFinite
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureIsFractionRing
attribute [local instance] sourceGaloisWPlaceIntegralClosureIsFractionRing
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureIsDedekind
attribute [local instance] sourceGaloisWPlaceIntegralClosureIsDedekind
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureAction
attribute [local instance] sourceGaloisWPlaceIntegralClosureAction
attribute [local instance] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWPlaceIntegralClosureIsGaloisGroup
attribute [local instance] sourceGaloisWPlaceIntegralClosureIsGaloisGroup

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.sourceGaloisWInfinity_fundamental_identity_relativeDegree (m : ℕ) :
    Set.ncard (SourceGaloisWInfinityPrime m) *
        (sourceGaloisWInfinityRamificationIndex m *
          sourceGaloisWInfinityInertiaDegree m) =
      sourceGaloisWRelativeDegree m := by sorry
