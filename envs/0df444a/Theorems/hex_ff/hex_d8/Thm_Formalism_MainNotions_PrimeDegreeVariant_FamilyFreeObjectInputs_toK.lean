-- Prove2me | Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
-- name    : Formalism.MainNotions.PrimeDegreeVariant.FamilyFreeObjectInputs.toK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:37:13.579493+00:00
-- url     : https://prove2.me/theorems/ffd81629-d960-48d4-a459-f85f851ed1fc
-- title:
--   Family Free Object Inputs: to K
-- statement:
--   The Family Free Object Inputs construction uses the to K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1958-L1960
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1958-L1960

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions
variable {ε : ℝ}

theorem Formalism.MainNotions.PrimeDegreeVariant.FamilyFreeObjectInputs.toK {Fm : FamP ε} {YF : ProvF Fm} (h : FamilyFreeObjectInputs Fm YF) (hL : familySmallScalarCond Fm) : AdmFK Fm YF := by sorry
