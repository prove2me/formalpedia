-- Prove2me | Theorems.hex_e1.hex_36.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_zeroSub_coe
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.mem_zeroSub_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:11.194663+00:00
-- url     : https://prove2.me/theorems/e13641e3-dfd9-5f28-8121-e0f995dffb61
-- title:
--   Local Length Bound: mem zero Sub coe
-- statement:
--   The Local Length Bound construction uses the mem zero Sub coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/MemZeroSubCoe.lean#L105-L115

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.mem_zeroSub_coe {LL : Type} [Field LL] [Algebra O LL] {U : Type} [AddCommGroup U]
    [Module LL U] (A : Submodule O FF) (φ : ↥A →+ U)
    (hφ : ∀ (c : O) (x : ↥A), φ (c • x) = algebraMap O LL c • φ x) (x : ↥A) :
    (x : FF) ∈ zeroSub A φ hφ ↔ φ x = 0 := by sorry
