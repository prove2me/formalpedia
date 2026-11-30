-- Prove2me | Theorems.hex_f5.hex_a4.Thm_GlobalTheory_SBRestrict_eq_SB_of_restrict
-- name    : GlobalTheory.SBRestrict.eq_SB_of_restrict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:36.978546+00:00
-- url     : https://prove2.me/theorems/f5a4f0b9-31ea-4620-a82c-ccb849c329da
-- title:
--   SBRestrict: eq SB of restrict
-- statement:
--   The SBRestrict construction uses the eq SB of restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L69-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean#L69-L120

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SBRestrict
open Classical

theorem GlobalTheory.SBRestrict.eq_SB_of_restrict : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (ψ0 : AddChar k ℂ), Continuous ψ0 →
    (∀ x : k, ‖ψ0 x‖ = 1) → ψ0 ≠ 1 → ∀ (I : Set (Y × Y')) (S : Submodule ℂ (Matrix Y Y' k → ℂ)),
    S ≤ GlobalTheory.WeilM.SB (Matrix Y Y' k) →
    (∀ φ ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k), (∀ t : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → t r q = 0) → φ t = 0) → φ ∈ S) →
    (∀ x : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → x r q = 0) → ∀ φ ∈ S, (fun t => φ (t + x)) ∈ S) →
    (∀ z : Matrix Y Y' k, ∀ φ ∈ S, (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ t) ∈ S) →
    ∀ φ₀ ∈ S, ∀ t₀ : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → t₀ r q = 0) → φ₀ t₀ ≠ 0 → S = GlobalTheory.WeilM.SB (Matrix Y Y' k) := by sorry
