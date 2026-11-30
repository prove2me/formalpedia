-- Prove2me | Theorems.hex_f2.hex_1a.Thm_GlobalTheory_LFun_SatCompare_heckeVec_smul
-- name    : GlobalTheory.LFun.SatCompare.heckeVec_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:54:01.253055+00:00
-- url     : https://prove2.me/theorems/f21a02af-a0e4-5c4f-82be-b7f50f560c35
-- title:
--   Sat Compare: hecke Vec smul
-- statement:
--   The Sat Compare construction uses the hecke Vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeVecMemFixed.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeVecMemFixed.lean#L67-L68

import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SatCompare
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} {K : Subgroup G}
  {f f' : G → ℂ} {x : V}

theorem GlobalTheory.LFun.SatCompare.heckeVec_smul (hK : IsCommensurated K) (hf : f ∈ Hecke ℂ K) (c : ℂ) (x : V) :
    heckeVec ρ K f (c • x) = c • heckeVec ρ K f x := by sorry
