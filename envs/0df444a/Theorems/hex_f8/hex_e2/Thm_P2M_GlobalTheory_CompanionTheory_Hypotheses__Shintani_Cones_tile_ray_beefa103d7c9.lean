-- Prove2me | Theorems.hex_f8.hex_e2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_ray_beefa103d7c9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_ray_beefa103d7c9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:30.250744+00:00
-- url     : https://prove2.me/theorems/f8e2d82e-8813-4c25-833e-49bde342515f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile ray beefa103d7c9: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile ray beefa103d7c9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile ray beefa103d7c9 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile ray beefa103d7c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CongSubgroup.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CongSubgroup.lean#L27-L28

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_ray_beefa103d7c9 (P : Set V) (v : V) (hv : v ≠ 0) (hP : v ∈ P) : Tile P (fun _ => True) (coneOn {v}) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«tile_ray» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_ray_beefa103d7c9
