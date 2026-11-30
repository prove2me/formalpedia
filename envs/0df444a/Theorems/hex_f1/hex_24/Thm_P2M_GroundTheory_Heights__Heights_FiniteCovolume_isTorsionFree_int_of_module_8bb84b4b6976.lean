-- Prove2me | Theorems.hex_f1.hex_24.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isTorsionFree_int_of_module_8bb84b4b6976
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isTorsionFree_int_of_module_8bb84b4b6976
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:31.587746+00:00
-- url     : https://prove2.me/theorems/f12485c1-c295-53e7-a0e3-a8ed5d1cb848
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Torsion Free int of module 8bb84b4b6976: P2 M Ground Theory Heights  Heights Finite Covolume is Torsion Free int of module 8bb84b4b6976
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Torsion Free int of module 8bb84b4b6976 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Torsion Free int of module 8bb84b4b6976 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L47-L51

import Mathlib
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isTorsionFree_int_of_module_8bb84b4b6976 (K' V' : Type*) [Field K'] [CharZero K'] [AddCommGroup V']
    [Module K' V'] : Module.IsTorsionFree ℤ V' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isTorsionFree_int_of_module» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isTorsionFree_int_of_module_8bb84b4b6976
