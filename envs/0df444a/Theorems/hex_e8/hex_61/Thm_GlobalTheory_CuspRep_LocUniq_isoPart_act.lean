-- Prove2me | Theorems.hex_e8.hex_61.Thm_GlobalTheory_CuspRep_LocUniq_isoPart_act
-- name    : GlobalTheory.CuspRep.LocUniq.isoPart_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:08:09.089709+00:00
-- url     : https://prove2.me/theorems/e861be4d-11a0-5f17-a99a-9f06ae7c7607
-- title:
--   Loc Uniq: iso Part act
-- statement:
--   The Loc Uniq construction uses the iso Part act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean#L32-L36

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocUniq
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CuspRep.LocUniq.isoPart_act (σ : Representation ℂ G W) (ρ : Representation ℂ G V) (g : G) {x : V} (hx : x ∈ isoPart σ ρ) :
    ρ g x ∈ isoPart σ ρ := by sorry
