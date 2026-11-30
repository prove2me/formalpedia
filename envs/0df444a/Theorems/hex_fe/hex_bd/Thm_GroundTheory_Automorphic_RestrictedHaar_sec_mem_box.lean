-- Prove2me | Theorems.hex_fe.hex_bd.Thm_GroundTheory_Automorphic_RestrictedHaar_sec_mem_box
-- name    : GroundTheory.Automorphic.RestrictedHaar.sec_mem_box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:05.222858+00:00
-- url     : https://prove2.me/theorems/febdd1c9-3d97-41bf-a1f7-1452f61ab054
-- title:
--   Restricted Haar: sec mem box
-- statement:
--   The Restricted Haar construction uses the sec mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L127-L130

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))

theorem GroundTheory.Automorphic.RestrictedHaar.sec_mem_box (T : Finset ι) (a : (i : T) → G i) : sec C T a ∈ box C T := by sorry
