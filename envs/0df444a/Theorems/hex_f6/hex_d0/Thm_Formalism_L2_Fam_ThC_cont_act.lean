-- Prove2me | Theorems.hex_f6.hex_d0.Thm_Formalism_L2_Fam_ThC_cont_act
-- name    : Formalism.L2.Fam.ThC.cont_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:58.708752+00:00
-- url     : https://prove2.me/theorems/f6d09dd4-8289-53b8-8c00-c1b106d5cb1f
-- title:
--   Th C: cont act
-- statement:
--   The Th C construction uses the cont act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L71-L74

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Fam.ThC.cont_act {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {m n : ℕ} (c : R)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Continuous fun x : Matrix (Fin m) (Fin n) R => c • (A * x * B) := by sorry
