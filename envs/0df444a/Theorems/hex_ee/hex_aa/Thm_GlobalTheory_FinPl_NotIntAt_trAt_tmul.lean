-- Prove2me | Theorems.hex_ee.hex_aa.Thm_GlobalTheory_FinPl_NotIntAt_trAt_tmul
-- name    : GlobalTheory.FinPl.NotIntAt.trAt_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:12:50.57552+00:00
-- url     : https://prove2.me/theorems/eeaad848-5158-5a3d-acae-3532f82435ca
-- title:
--   Not Int At: tr At tmul
-- statement:
--   The Not Int At construction uses the tr At tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdeleSupportedAtPlaceNotIntegral.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAdeleSupportedAtPlaceNotIntegral.lean#L19-L22

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_71.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdeleSupportedAtPlaceNotIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.FinPl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.NotIntAt
variable {D : D7}

theorem GlobalTheory.FinPl.NotIntAt.trAt_tmul (v : Pl D) (a : Af D.host.F) (x : D.host.E) :
    trAt D v (a ⊗ₜ[D.host.F] x) =
      algebraMap D.host.F (Fv D.host.F v) (Algebra.trace D.host.F D.host.E x) * evalV D.host.F v a := by sorry
