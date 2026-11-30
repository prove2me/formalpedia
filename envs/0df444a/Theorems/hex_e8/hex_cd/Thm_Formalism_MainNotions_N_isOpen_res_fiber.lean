-- Prove2me | Theorems.hex_e8.hex_cd.Thm_Formalism_MainNotions_N_isOpen_res_fiber
-- name    : Formalism.MainNotions.N.isOpen_res_fiber
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:59:02.097309+00:00
-- url     : https://prove2.me/theorems/e8cd9f8e-ef10-5f64-9649-a02356dd4af7
-- title:
--   N: is Open res fiber
-- statement:
--   The N construction uses the is Open res fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L58-L70

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise

theorem Formalism.MainNotions.N.isOpen_res_fiber (D : D7) (a : D.nd.Loc) (c : IsLocalRing.ResidueField (D.nd.O a)) :
    IsOpen {y : D.nd.O a | IsLocalRing.residue (D.nd.O a) y = c} := by sorry
