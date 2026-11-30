-- Prove2me | Theorems.hex_e0.hex_0d.Thm_GlobalTheory_OscExpDeriv_coeff_pow_eq_zero_of_degree_lt
-- name    : GlobalTheory.OscExpDeriv.coeff_pow_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:20:45.403839+00:00
-- url     : https://prove2.me/theorems/e00d522a-fd91-4d8a-b62d-85c374122df0
-- title:
--   Osc Exp Deriv: coeff pow eq zero of degree lt
-- statement:
--   The Osc Exp Deriv construction uses the coeff pow eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffPowEqZeroOfDegreeLt.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffPowEqZeroOfDegreeLt.lean#L11-L25

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscExpDeriv

theorem GlobalTheory.OscExpDeriv.coeff_pow_eq_zero_of_degree_lt {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ)
    (hq : MvPolynomial.coeff 0 q = 0) (n : ℕ) :
    ∀ γ : σ →₀ ℕ, γ.degree < n → MvPolynomial.coeff γ (q ^ n) = 0 := by sorry
