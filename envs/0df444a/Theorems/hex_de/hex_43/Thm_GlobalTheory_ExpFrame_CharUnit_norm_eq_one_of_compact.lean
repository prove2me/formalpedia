-- Prove2me | Theorems.hex_de.hex_43.Thm_GlobalTheory_ExpFrame_CharUnit_norm_eq_one_of_compact
-- name    : GlobalTheory.ExpFrame.CharUnit.norm_eq_one_of_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:50.521865+00:00
-- url     : https://prove2.me/theorems/de439b62-39da-5971-b3e6-57ce73473a97
-- title:
--   Char Unit: norm eq one of compact
-- statement:
--   The Char Unit construction uses the norm eq one of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGaloisCharacterPadicAlgClosureEqOne.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormGaloisCharacterPadicAlgClosureEqOne.lean#L16-L32

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_30.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisCharacterPadicAlgClosureEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ExpFrame Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N ReciprocityTheory.Gal Formalism.ConjugateSelfDual Polynomial
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.CharUnit
open NumberField Polynomial

theorem GlobalTheory.ExpFrame.CharUnit.norm_eq_one_of_compact {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [NormedField K] (χ : Γ →* Kˣ) (hc : Continuous fun g => ((χ g : Kˣ) : K)) (g : Γ) :
    ‖((χ g : Kˣ) : K)‖ = 1 := by sorry
