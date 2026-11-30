-- Prove2me | Theorems.hex_e3.hex_92.Thm_GlobalTheory_BundleIsoGlue_intVec_mem
-- name    : GlobalTheory.BundleIsoGlue.intVec_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:00:50.372845+00:00
-- url     : https://prove2.me/theorems/e3928d56-e1c1-48f3-8407-71e133e8626b
-- title:
--   Bundle Iso Glue: int Vec mem
-- statement:
--   The Bundle Iso Glue construction uses the int Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L27-L28

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}

theorem GlobalTheory.BundleIsoGlue.intVec_mem (n : Fin g ⊕ Fin g → ℤ) : (fun i => (n i : ℝ)) ∈ stdLat g := by sorry
