-- Prove2me | Theorems.hex_e7.hex_6c.Thm_GroundTheory_Automorphic_RestrictedHaar_box_mono
-- name    : GroundTheory.Automorphic.RestrictedHaar.box_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:13:41.427091+00:00
-- url     : https://prove2.me/theorems/e76c3a08-fc96-489f-9b98-e406876c729f
-- title:
--   Restricted Haar: box mono
-- statement:
--   The Restricted Haar construction uses the box mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L66-L67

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

theorem GroundTheory.Automorphic.RestrictedHaar.box_mono {T T' : Finset ι} (h : T ⊆ T') : box C T ≤ box C T' := by sorry
