-- Prove2me | Theorems.hex_ff.hex_d7.Thm_GlobalTheory_CondTieChoice_zeta_eq_locChar
-- name    : GlobalTheory.CondTieChoice.zeta_eq_locChar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:31.370217+00:00
-- url     : https://prove2.me/theorems/ffd738dd-4ab1-5ced-8cf8-3ad2723a9bdc
-- title:
--   Cond Tie Choice: zeta eq loc Char
-- statement:
--   The Cond Tie Choice construction uses the zeta eq loc Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L223-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConductorRootSubOneLengthLeTameValue.lean#L223-L226

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {D : D7}

theorem GlobalTheory.CondTieChoice.zeta_eq_locChar (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∈ D.nd.Q i) :
    D.nd.zeta i v = ((D.ntw.psiL i (D.nd.gam0 i v) : (D.nd.O i)ˣ) : D.nd.O i) := by sorry
