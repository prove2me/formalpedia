-- Prove2me | Theorems.hex_e6.hex_58.Thm_P2M_GlobalTheory_ConjExt_pow_apply__23610fff947c
-- name    : P2M_GlobalTheory_ConjExt_pow_apply__23610fff947c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:16:01.594936+00:00
-- url     : https://prove2.me/theorems/e6589949-2f91-5c47-ac6a-088271b6bbc8
-- title:
--   P2 M Global Theory Conj Ext pow apply  23610fff947c: P2 M Global Theory Conj Ext pow apply  23610fff947c
-- statement:
--   The P2 M Global Theory Conj Ext pow apply  23610fff947c construction uses the P2 M Global Theory Conj Ext pow apply  23610fff947c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowEqOneOfChrEq.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowEqOneOfChrEq.lean#L20-L21

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtAComap
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_06.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterPowEqOneFiniteIdelesOfOrderDvd
import Definitions.hex_f0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOneOfChrEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjExt
open Formalism.L2.Host
variable {D : D7} {T N : Type}

theorem P2M_GlobalTheory_ConjExt_pow_apply__23610fff947c {E : Type} [Field E] [NumberField E] (χ : HChar E) (a : ℕ) (x) : (χ ^ a).1 x = χ.1 x ^ a := by sorry

alias «GlobalTheory».«ConjExt».«pow_apply'» := P2M_GlobalTheory_ConjExt_pow_apply__23610fff947c
