-- Prove2me | Theorems.hex_f4.hex_7b.Thm_GlobalTheory_HeisDisj_cA_smul
-- name    : GlobalTheory.HeisDisj.cA_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:04:11.708291+00:00
-- url     : https://prove2.me/theorems/f47b84ae-6849-5da9-a65e-3f460adae97a
-- title:
--   Heis Disj: c A smul
-- statement:
--   The Heis Disj construction uses the c A smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergOperatorDisjointSupportSmulAdd.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergOperatorDisjointSupportSmulAdd.lean#L12-L16

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorDisjointSupportSmulAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisDisj
variable {D : D7}

theorem GlobalTheory.HeisDisj.cA_smul (c : AF D.host.F) (z : AE D) : cA D (c • z) = c • cA D z := by sorry
