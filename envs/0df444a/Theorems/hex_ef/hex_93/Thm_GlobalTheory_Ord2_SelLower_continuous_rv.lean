-- Prove2me | Theorems.hex_ef.hex_93.Thm_GlobalTheory_Ord2_SelLower_continuous_rv
-- name    : GlobalTheory.Ord2.SelLower.continuous_rv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:00:28.841744+00:00
-- url     : https://prove2.me/theorems/ef93ec1b-acdb-5bac-8a89-2c07d2993a97
-- title:
--   Sel Lower: continuous rv
-- statement:
--   The Sel Lower construction uses the continuous rv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerModPrimePowInjectsResidualSelmer.lean#L81-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerModPrimePowInjectsResidualSelmer.lean#L81-L95

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependent
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerModPrimePowInjectsResidualSelmer
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelLower
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.Ord2.SelLower.continuous_rv (c : Coef l) (n : ℕ) {y : G ℚ Ω → Fin 2 → Qbar l} (hyc : Continuous y)
    (hO : ∀ s i, y s i ∈ c.O) : Continuous fun s => rv c n (y s) := by sorry
