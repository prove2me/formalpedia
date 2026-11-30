-- Prove2me | Theorems.hex_e0.hex_eb.Thm_GlobalTheory_CuspRep_zalg_eq_adjoin_finite_caps
-- name    : GlobalTheory.CuspRep.zalg_eq_adjoin_finite_caps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:41:26.894117+00:00
-- url     : https://prove2.me/theorems/e0ebb19a-7c09-5d7b-bf3e-45e9dbebc8ee
-- title:
--   Cusp Rep: zalg eq adjoin finite caps
-- statement:
--   The Cusp Rep construction uses the zalg eq adjoin finite caps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZalgEqAdjoinFiniteCapelli.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZalgEqAdjoinFiniteCapelli.lean#L13-L36

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_6b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodes
import Definitions.hex_c7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZalgEqAdjoinFiniteCapelli
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.CuspRep
open Finset

theorem GlobalTheory.CuspRep.zalg_eq_adjoin_finite_caps : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ),
    ∃ T : Finset (Module.End ℂ (Sm E b)), (∀ t ∈ T, ∃ (τ : E →+* ℂ) (u : ℂ), t = cap τ u) ∧
      Zalg E b = Algebra.adjoin ℂ (T : Set (Module.End ℂ (Sm E b))) := by sorry
