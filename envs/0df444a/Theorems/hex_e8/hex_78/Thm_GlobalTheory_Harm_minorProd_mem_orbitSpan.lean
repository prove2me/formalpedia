-- Prove2me | Theorems.hex_e8.hex_78.Thm_GlobalTheory_Harm_minorProd_mem_orbitSpan
-- name    : GlobalTheory.Harm.minorProd_mem_orbitSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:01:54.9174+00:00
-- url     : https://prove2.me/theorems/e878a1bb-0647-46b1-9748-02544a1e4507
-- title:
--   Harm: minor Prod mem orbit Span
-- statement:
--   The Harm construction uses the minor Prod mem orbit Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L267-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMinorProdEqSmulColActBasePoly.lean#L267-L271

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)

theorem GlobalTheory.Harm.minorProd_mem_orbitSpan {ε : T → Fin p → Fin n → K} {φ : T → Fin q → Fin n → K}
    (hp : IsPerp ε φ) : minorProd c c' ε φ ∈ orbitSpan K h c c' := by sorry
