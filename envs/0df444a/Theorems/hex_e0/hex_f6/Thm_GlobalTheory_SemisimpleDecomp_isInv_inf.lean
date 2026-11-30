-- Prove2me | Theorems.hex_e0.hex_f6.Thm_GlobalTheory_SemisimpleDecomp_isInv_inf
-- name    : GlobalTheory.SemisimpleDecomp.isInv_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:23.524179+00:00
-- url     : https://prove2.me/theorems/e0f697dd-5c40-4a0c-8f41-77c9b1cbdc99
-- title:
--   Semisimple Decomp: is Inv inf
-- statement:
--   The Semisimple Decomp construction uses the is Inv inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L9-L11

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SemisimpleDecomp
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.SemisimpleDecomp.isInv_inf {ρ : Γ →* GL (Fin a) k} {U V : Submodule k (Fin a → k)} (hU : IsInv ρ U)
    (hV : IsInv ρ V) : IsInv ρ (U ⊓ V) := by sorry
