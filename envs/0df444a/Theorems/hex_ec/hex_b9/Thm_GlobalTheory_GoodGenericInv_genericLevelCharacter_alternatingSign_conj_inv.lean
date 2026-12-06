-- Prove2me | Theorems.hex_ec.hex_b9.Thm_GlobalTheory_GoodGenericInv_genericLevelCharacter_alternatingSign_conj_inv
-- name    : GlobalTheory.GoodGenericInv.genericLevelCharacter_alternatingSign_conj_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:55:34.880582+00:00
-- url     : https://prove2.me/theorems/ecb981ed-3918-5ac9-8eb8-e64c9c1db7ef
-- title:
--   Good Generic Inv: generic Level Character alternating Sign conj inv
-- statement:
--   The Good Generic Inv construction uses the generic Level Character alternating Sign conj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericLevelCharacterAlternatingSignConjInv.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericLevelCharacterAlternatingSignConjInv.lean#L84-L95

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_2f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericLevelCharacterAlternatingSignConjInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField Matrix Formalism.DivisionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GoodGenericInv
variable {E : Type} [Field E] [NumberField E] {Pg : Finset (Pl E)} {r : ℕ}

theorem GlobalTheory.GoodGenericInv.genericLevelCharacter_alternatingSign_conj_inv (ψ : ∀ PP : Pl E, AddChar (kP PP) ℂ) {x : G0 Pg r} (hx : x ∈ (P0 Pg r ψ).H) :
    (P0 Pg r ψ).chi ⟨alternatingSignDiagonalLevelGroup Pg r * x * (alternatingSignDiagonalLevelGroup Pg r)⁻¹, alternatingSignDiagonal_conj_mem_genericLevel ψ hx⟩ = ((P0 Pg r ψ).chi ⟨x, hx⟩)⁻¹ := by sorry
