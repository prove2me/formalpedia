-- Prove2me | Theorems.hex_e9.hex_89.Thm_GlobalTheory_IsoPull_hasInfChar_pullSub
-- name    : GlobalTheory.IsoPull.hasInfChar_pullSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:51:18.598687+00:00
-- url     : https://prove2.me/theorems/e989e699-3dd8-5bf1-b5f9-72ccba85b16f
-- title:
--   Iso Pull: has Inf Char pull Sub
-- statement:
--   The Iso Pull construction uses the has Inf Char pull Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L353-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L353-L358

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M]
  {a : ℕ} (e : K ≃+* M)

theorem GlobalTheory.IsoPull.hasInfChar_pullSub {π : CuspSub M a} {σ : K →+* ℂ} {m : Multiset ℂ}
    (h : π.HasInfChar (σ.comp e.symm.toRingHom) m) : (pullSub e π).HasInfChar σ m := by sorry
