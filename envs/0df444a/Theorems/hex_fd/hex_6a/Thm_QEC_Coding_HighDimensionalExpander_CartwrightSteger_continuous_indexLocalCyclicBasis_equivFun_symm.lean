-- Prove2me | Theorems.hex_fd.hex_6a.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_continuous_indexLocalCyclicBasis_equivFun_symm
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.continuous_indexLocalCyclicBasis_equivFun_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:40:18.227296+00:00
-- url     : https://prove2.me/theorems/fd6a5091-d9af-41a1-a400-cad4adabed64
-- title:
--   Cartwright Steger: continuous index Local Cyclic Basis equiv Fun symm
-- statement:
--   Reassembly from the selected local cyclic coordinates is continuous in
--   the coefficientwise matrix topology.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/PrasadSpecialization.lean#L4052-L4061
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Arithmetic/PrasadSpecialization.lean#L4052-L4061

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
open scoped PowerSeries.WithPiTopology Topology WithZeroTopology Multiplicative
open MonoidWithZeroHom.ValueGroup₀
open Filter
attribute [local instance] QEC.Coding.HighDimensionalExpander.CartwrightSteger.selectedPlaceResidueFieldTopologicalSpace
attribute [local instance] QEC.Coding.HighDimensionalExpander.CartwrightSteger.selectedPlaceResidueFieldDiscreteTopology

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.continuous_indexLocalCyclicBasis_equivFun_symm
    (P : BasePrime) (r : Rank) (level : Nat) :
    Continuous
      (indexLocalCyclicBasis P r level).equivFun.symm := by sorry
