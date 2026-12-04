-- Prove2me | Theorems.hex_fd.hex_8e.Thm_GlobalTheory_ClassRegroup_sum_pi_regroup
-- name    : GlobalTheory.ClassRegroup.sum_pi_regroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:13:19.685313+00:00
-- url     : https://prove2.me/theorems/fd8eea6f-74c6-50f2-b116-a76752b3266b
-- title:
--   Class Regroup: sum pi regroup
-- statement:
--   The Class Regroup construction uses the sum pi regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L231-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqVolMulSum.lean#L231-L276

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup

theorem GlobalTheory.ClassRegroup.sum_pi_regroup {ι : Type} [Fintype ι] [DecidableEq ι] {X A B : ι → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (wa : ∀ v, A v → ℂ) (pa : ∀ v, A v → X v) (wb : ∀ v, B v → ℂ) (pb : ∀ v, B v → X v) (P : ∀ v, (X v → ℂ) → Prop)
    (hP : ∀ v g, P v g → ∑ a, wa v a * g (pa v a) = ∑ b, wb v b * g (pb v b)) (f : (∀ v, X v) → ℂ)
    (hf : ∀ v (x : ∀ v, X v), P v fun z => f (Function.update x v z)) :
    ∑ α : (∀ v, A v), (∏ v, wa v (α v)) * f (fun v => pa v (α v)) =
      ∑ β : (∀ v, B v), (∏ v, wb v (β v)) * f (fun v => pb v (β v)) := by sorry
