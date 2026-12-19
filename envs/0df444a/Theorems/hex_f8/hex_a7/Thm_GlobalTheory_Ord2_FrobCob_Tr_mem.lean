-- Prove2me | Theorems.hex_f8.hex_a7.Thm_GlobalTheory_Ord2_FrobCob_Tr_mem
-- name    : GlobalTheory.Ord2.FrobCob.Tr_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:18:59.106523+00:00
-- url     : https://prove2.me/theorems/f8a72917-a6e0-5c0e-88c1-52de9f08d186
-- title:
--   Frob Cob: Tr mem
-- statement:
--   The Frob Cob construction uses the Tr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoCocycleModPowCoboundaryOfFrobeniusSplit.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwoCocycleModPowCoboundaryOfFrobeniusSplit.lean#L46-L49

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoCocycleModPowCoboundaryOfFrobeniusSplit
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FrobCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.FrobCob.Tr_mem (c : Coef l) (ξ : G ℚ Ω → G ℚ Ω → Qbar l) (g : G ℚ Ω) (hint : ∀ s t, ξ s t ∈ c.O) :
    ∀ j, Tr ξ g j ∈ c.O
  := by sorry
