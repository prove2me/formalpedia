-- Prove2me | Theorems.hex_dc.hex_e3.Thm_GlobalTheory_FunObj_SqNum_LowVal_natCast_not_mem
-- name    : GlobalTheory.FunObj.SqNum.LowVal.natCast_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:56:04.458375+00:00
-- url     : https://prove2.me/theorems/dce3e296-9ab1-57cb-a7c2-172a4e46ac46
-- title:
--   Low Val: nat Cast not mem
-- statement:
--   The Low Val construction uses the nat Cast not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationMinpolyCoeffZeroGeOfPowMulIntegral.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationMinpolyCoeffZeroGeOfPowMulIntegral.lean#L30-L36

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_e7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegral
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
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.SqNum.LowVal

theorem GlobalTheory.FunObj.SqNum.LowVal.natCast_not_mem {K : Type} [Field K] [NumberField K] {w : Formalism.PairingDivisionLocalBalance.Pl K} {l n : ℕ} (hn : n.Coprime l)
    (hw : (l : 𝓞 K) ∈ w.asIdeal) : (n : 𝓞 K) ∉ w.asIdeal := by sorry
