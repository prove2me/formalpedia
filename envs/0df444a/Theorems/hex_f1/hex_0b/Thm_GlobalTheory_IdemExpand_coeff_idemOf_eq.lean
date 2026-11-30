-- Prove2me | Theorems.hex_f1.hex_0b.Thm_GlobalTheory_IdemExpand_coeff_idemOf_eq
-- name    : GlobalTheory.IdemExpand.coeff_idemOf_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:32.250737+00:00
-- url     : https://prove2.me/theorems/f10bb6f9-771b-4414-ac18-5a4475e6c56c
-- title:
--   Idem Expand: coeff idem Of eq
-- statement:
--   The Idem Expand construction uses the coeff idem Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralIdempotentEqSumCharacterIdempotents.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralIdempotentEqSumCharacterIdempotents.lean#L7-L14

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_84.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralIdempotentEqSumCharacterIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
open GlobalTheory GlobalTheory.IdemExpand

theorem GlobalTheory.IdemExpand.coeff_idemOf_eq {G : Type} [Group G] [Fintype G] (X : Finset (G → ℂ)) (t : G) :
    (idemOf X).coeff t = ∑ χ ∈ X, χ 1 / (Fintype.card G : ℂ) * χ t⁻¹ := by sorry
