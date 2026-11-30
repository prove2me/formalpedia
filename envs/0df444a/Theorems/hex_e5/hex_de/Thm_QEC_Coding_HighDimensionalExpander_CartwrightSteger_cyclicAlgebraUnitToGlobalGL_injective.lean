-- Prove2me | Theorems.hex_e5.hex_de.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_cyclicAlgebraUnitToGlobalGL_injective
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicAlgebraUnitToGlobalGL_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:46:57.18075+00:00
-- url     : https://prove2.me/theorems/e5de3eb5-7e80-4bc1-8aab-00928fda2da5
-- title:
--   Cartwright Steger: cyclic Algebra Unit To Global GL injective
-- statement:
--   The Cartwright Steger construction uses the cyclic Algebra Unit To Global GL injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/PrasadSpecialization.lean#L5444-L5447
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/PrasadSpecialization.lean#L5444-L5447

import Definitions.hex_77.hex_1f.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_IntrinsicStrongApproximation
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.IsOpenUnits
import Definitions.hex_f9.hex_52.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_PrasadSpecialization
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped TensorProduct
open scoped commutatorElement
open Topology

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicAlgebraUnitToGlobalGL_injective
    (P : BasePrime) (r : Rank) :
    Function.Injective (cyclicAlgebraUnitToGlobalGL P r) := by sorry
