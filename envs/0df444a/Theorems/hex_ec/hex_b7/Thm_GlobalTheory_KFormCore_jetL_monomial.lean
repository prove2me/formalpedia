-- Prove2me | Theorems.hex_ec.hex_b7.Thm_GlobalTheory_KFormCore_jetL_monomial
-- name    : GlobalTheory.KFormCore.jetL_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:10:02.853482+00:00
-- url     : https://prove2.me/theorems/ecb79faa-ad26-5be4-8371-8fadac4e19ed
-- title:
--   KForm Core: jet L monomial
-- statement:
--   The KForm Core construction uses the jet L monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLSubR.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConstantCoeffJetLSubR.lean#L19-L24

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLSubR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KFormCore
variable {K : Type} [Field K] {σ σ' δ δ' : Type}

theorem GlobalTheory.KFormCore.jetL_monomial (J : (δ →₀ ℕ) → K) (m : σ ⊕ δ →₀ ℕ) (c : K) :
    jetL J (monomial m c) = monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
      (c * J (m.comapDomain Sum.inr Sum.inr_injective.injOn)) := by sorry
