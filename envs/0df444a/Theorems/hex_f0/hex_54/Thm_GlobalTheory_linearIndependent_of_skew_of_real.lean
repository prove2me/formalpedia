-- Prove2me | Theorems.hex_f0.hex_54.Thm_GlobalTheory_linearIndependent_of_skew_of_real
-- name    : GlobalTheory.linearIndependent_of_skew_of_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:38:51.919421+00:00
-- url     : https://prove2.me/theorems/f054cac6-9ecd-4c13-a0a3-a356f4571f4c
-- title:
--   Global Theory: linear Independent of skew of real
-- statement:
--   The Global Theory construction uses the linear Independent of skew of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealIndependentSkewMatrices.lean#L8-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealIndependentSkewMatrices.lean#L8-L71

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory

theorem GlobalTheory.linearIndependent_of_skew_of_real : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E]
    {r n : ℕ} (G : Matrix (Fin r) (Fin r) E), G.det ≠ 0 →
    ∀ e : Fin n → Matrix (Fin r) (Fin r) E, (∀ i, (e i)ᵀ * G + G * (e i).map cc = 0) →
    LinearIndependent (maximalRealSubfield E) e → LinearIndependent E e := by sorry
