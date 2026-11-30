-- Prove2me | Theorems.hex_f3.hex_8e.Thm_GlobalTheory_T_ae_measure_smul_preimage_fundamentalDomain_eq
-- name    : GlobalTheory.T.ae_measure_smul_preimage_fundamentalDomain_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:27.860214+00:00
-- url     : https://prove2.me/theorems/f38e75b6-86f3-4eeb-a84a-e1cbfdf5cf66
-- title:
--   T: ae measure smul preimage fundamental Domain eq
-- statement:
--   The T construction uses the ae measure smul preimage fundamental Domain eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AeMeasureSmulPreimageFundamentalDomainEqStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AeMeasureSmulPreimageFundamentalDomainEqStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEq
import Mathlib
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_b1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ae_measure_smul_preimage_fundamentalDomain_eq : ∀ (S X : Type) [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X] [MeasurableSMul₂ S X] [MeasurableMul₂ S] [MeasurableInv S] (ν : Measure S) [SFinite ν] [ν.IsMulLeftInvariant] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure S X μ] (Γ : Subgroup S) [Countable Γ] (D : Set X), MeasurableSet D → IsFundamentalDomain Γ D μ → ∀ (E : Set S), IsFundamentalDomain Γ E ν → ∀ᵐ y ∂μ, ν {s | s • y ∈ D} = ν E := by sorry
