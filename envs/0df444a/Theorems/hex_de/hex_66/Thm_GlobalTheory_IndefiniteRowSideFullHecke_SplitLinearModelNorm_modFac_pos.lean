-- Prove2me | Theorems.hex_de.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitLinearModelNorm_modFac_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.modFac_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:31:42.335531+00:00
-- url     : https://prove2.me/theorems/de66c78b-88da-5b11-a628-ce36a7bd981d
-- title:
--   Split Linear Model Norm: mod Fac pos
-- statement:
--   The Split Linear Model Norm construction uses the mod Fac pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitLinearModelNorm.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SplitLinearModelNorm.lean#L69-L70

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.modFac_pos (S T : HSp D) (x y : (AE D)ˣ) : 0 < modFac S T x y := by sorry
