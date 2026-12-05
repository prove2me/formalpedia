-- Prove2me | Theorems.hex_f7.hex_1a.Thm_GlobalTheory_T_inf_typeSpace_ne_bot_of_isotypicPart
-- name    : GlobalTheory.T.inf_typeSpace_ne_bot_of_isotypicPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:39:12.863588+00:00
-- url     : https://prove2.me/theorems/f71a89b9-4a81-5a46-9c24-1be341891700
-- title:
--   T: inf type Space ne bot of isotypic Part
-- statement:
--   The T construction uses the inf type Space ne bot of isotypic Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InfTypeSpaceNeBotOfIsotypicPartStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InfTypeSpaceNeBotOfIsotypicPartStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfTypeSpaceNeBotOfIsotypicPart
import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_a9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfTypeSpaceNeBotOfIsotypicPartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inf_typeSpace_ne_bot_of_isotypicPart : ∀ {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GQ L n) W) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (S : Submodule ℂ (GAf L n → W)), Formalism.L2.NG.IsSubrep ρ S → Formalism.L2.NG.isoTyp ρ S ⊓ Formalism.L2.NG.TypeSp ρ J χ ≠ ⊥ → S ⊓ Formalism.L2.NG.TypeSp ρ J χ ≠ ⊥ := by sorry
