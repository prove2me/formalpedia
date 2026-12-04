-- Prove2me | Theorems.hex_dd.hex_ba.Thm_GlobalTheory_FunObj_SqNum_IsMinPol_scaleRoots_eq
-- name    : GlobalTheory.FunObj.SqNum.IsMinPol.scaleRoots_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:18:00.195183+00:00
-- url     : https://prove2.me/theorems/ddba47e7-460f-5a3b-b892-5f65e1d8c223
-- title:
--   Is Min Pol: scale Roots eq
-- statement:
--   The Is Min Pol construction uses the scale Roots eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValuationNormOverDegreeSmulEqAddValuation.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValuationNormOverDegreeSmulEqAddValuation.lean#L9-L27

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_81.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationNormOverDegreeSmulEqAddValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum

theorem GlobalTheory.FunObj.SqNum.IsMinPol.scaleRoots_eq {K : Type} [Field K] {σ : K →+* ℂ} {β : ℂ} {u : K} {p q : K[X]}
    (hp : IsMinPol σ β p) (hq : IsMinPol σ (σ u * β) q) (hu : u ≠ 0) : q = p.scaleRoots u := by sorry
