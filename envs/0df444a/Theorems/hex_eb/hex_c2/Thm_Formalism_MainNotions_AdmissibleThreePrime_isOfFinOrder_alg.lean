-- Prove2me | Theorems.hex_eb.hex_c2.Thm_Formalism_MainNotions_AdmissibleThreePrime_isOfFinOrder_alg
-- name    : Formalism.MainNotions.AdmissibleThreePrime.isOfFinOrder_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:43.49083+00:00
-- url     : https://prove2.me/theorems/ebc23c4b-ee24-53f3-8a9c-997fdd3b626f
-- title:
--   Admissible Three Prime: is Of Fin Order alg
-- statement:
--   The Admissible Three Prime construction uses the is Of Fin Order alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ResidualIrreducibleOfTheoremThreePrime.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ResidualIrreducibleOfTheoremThreePrime.lean#L115-L118

import Mathlib
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AdmissibleThreePrime
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem Formalism.MainNotions.AdmissibleThreePrime.isOfFinOrder_alg {g : ℕ} [Fact g.Prime] (u : (ZMod g)ˣ) :
    IsOfFinOrder (algebraMap (ZMod g) (Formalism.CyclotomicNorms.Fbar g) (u : ZMod g)) := by sorry
