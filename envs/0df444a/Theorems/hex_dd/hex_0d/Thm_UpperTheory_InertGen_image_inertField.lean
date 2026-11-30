-- Prove2me | Theorems.hex_dd.hex_0d.Thm_UpperTheory_InertGen_image_inertField
-- name    : UpperTheory.InertGen.image_inertField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:40:11.323528+00:00
-- url     : https://prove2.me/theorems/dd0dad8b-c71b-5ab9-83d1-3aa33fd28fb3
-- title:
--   Inert Gen: image inert Field
-- statement:
--   The Inert Gen construction uses the image inert Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L74-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/InertGen.lean#L74-L111

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ)

theorem UpperTheory.InertGen.image_inertField {Ω : Type} [Field Ω] [IsAlgClosed Ω] (J : H.E →+* Ω) {l : ℕ} :
    ∃ z : Ω, z ^ ordCompl[l] H.condN = 1 ∧ ∀ x ∈ inertField H l, J x ∈ Subfield.closure {z} := by sorry
