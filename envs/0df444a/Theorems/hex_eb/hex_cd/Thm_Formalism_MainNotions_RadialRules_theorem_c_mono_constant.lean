-- Prove2me | Theorems.hex_eb.hex_cd.Thm_Formalism_MainNotions_RadialRules_theorem_c_mono_constant
-- name    : Formalism.MainNotions.RadialRules.theorem_c_mono_constant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:06.872268+00:00
-- url     : https://prove2.me/theorems/ebcd260d-2678-5fee-8a37-b363ab0e3e38
-- title:
--   Radial Rules: theorem c mono constant
-- statement:
--   The Radial Rules construction uses the theorem c mono constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialRules.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialRules.lean#L162-L169

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRules
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.MainNotions.RadialRules.theorem_c_mono_constant (D : Formalism.BasicNotions.D7) {C C' : ℝ} (Cv C1 C2 : ℝ) (hc : C ≤ C') (H : aux₃ D C Cv C1 C2) :
    aux₃ D C' Cv C1 C2 := by sorry
