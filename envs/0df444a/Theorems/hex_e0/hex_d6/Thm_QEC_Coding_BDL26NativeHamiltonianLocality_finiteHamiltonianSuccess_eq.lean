-- Prove2me | Theorems.hex_e0.hex_d6.Thm_QEC_Coding_BDL26NativeHamiltonianLocality_finiteHamiltonianSuccess_eq
-- name    : QEC.Coding.BDL26NativeHamiltonianLocality.finiteHamiltonianSuccess_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T12:07:26.286784+00:00
-- url     : https://prove2.me/theorems/e0d679cb-bd06-42aa-9e6d-8e9c3d3714ed
-- title:
--   BDL26 Native Hamiltonian Locality: finite Hamiltonian Success eq
-- statement:
--   The new tensor postcondition holds on every original successful history.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeHamiltonianLocality.lean#L152-L157
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeHamiltonianLocality.lean#L152-L157

import Definitions.hex_e4.hex_ce.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeFiniteComposition
import Definitions.hex_aa.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeHamiltonianLocality
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NativeHamiltonianLocality
open Classical MeasureTheory ProbabilityTheory
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RandomPerturbation BDL26RandomPhysicalLocality BDL26CSSHamiltonian
open PauliSymplectic Semantics
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open scoped ENNReal BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem QEC.Coding.BDL26NativeHamiltonianLocality.finiteHamiltonianSuccess_eq {L : ℝ} (p : GeometricParameters L) (N : ℕ) :
    finiteHamiltonianSuccess p N = BDL26NativeFiniteComposition.finiteSuccess p N := by sorry
