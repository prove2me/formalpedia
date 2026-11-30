-- Prove2me | Theorems.hex_ea.hex_f8.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_PSL_le_IndexCartwrightStegerImage_of_le_ambient
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.PSL_le_IndexCartwrightStegerImage_of_le_ambient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:50:59.061621+00:00
-- url     : https://prove2.me/theorems/eaf8f966-b339-44cd-bb5e-176e98678fe3
-- title:
--   Cartwright Steger: PSL le Index Cartwright Steger Image of le ambient
-- statement:
--   Once construction-specialized strong approximation places finite `PSL`
--   inside the explicit finite ambient reduction, the already proved normality,
--   nontrivial intersection, and simplicity force `PSL` into the finite
--   Cartwright--Steger image.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L5574-L5584
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/StrongApproximation.lean#L5574-L5584

import Definitions.hex_6b.hex_13.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_SimpleTransitivity
import Definitions.hex_74.hex_55.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Projective_SpecialLinear
import Definitions.hex_0e.hex_1d.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Order_Reduction
import Definitions.hex_bc.hex_b4.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicDivisionAlgebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Definitions.hex_22.hex_00.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_StrongApproximation
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups SphericalHecke.LocalTopology Valued

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.PSL_le_IndexCartwrightStegerImage_of_le_ambient
    (P : BasePrime) (r : Rank) (level : Nat)
    (hPSL : PSL P r level ≤ IndexCartwrightStegerAmbient P r level) :
    PSL P r level ≤ IndexCartwrightStegerImage P r level := by sorry
