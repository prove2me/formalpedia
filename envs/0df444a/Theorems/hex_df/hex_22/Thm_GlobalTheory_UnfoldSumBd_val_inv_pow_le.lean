-- Prove2me | Theorems.hex_df.hex_22.Thm_GlobalTheory_UnfoldSumBd_val_inv_pow_le
-- name    : GlobalTheory.UnfoldSumBd.val_inv_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:59.43365+00:00
-- url     : https://prove2.me/theorems/df22f762-38b8-5c92-8fbb-f07fcb75fecc
-- title:
--   Unfold Sum Bd: val inv pow le
-- statement:
--   The Unfold Sum Bd construction uses the val inv pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralPositionOneEqFiniteSum.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldingIntegralPositionOneEqFiniteSum.lean#L12-L22

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Definitions.hex_5b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSum
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralPositionOneEqFiniteSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSumBd
open GlobalTheory.SymChain GlobalTheory.SymBridge GlobalTheory.UnfoldSum

theorem GlobalTheory.UnfoldSumBd.val_inv_pow_le {k : Type} [Field k] [ValuativeRel k] (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1)
    {N A : ℕ} (h : N ≤ A) :
    valuation k (((ϖ ^ N)⁻¹ : kˣ) : k) ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by sorry
