-- Prove2me | Theorems.hex_f2.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_tile_of_card_lt_b6a5e3a54551
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_tile_of_card_lt_b6a5e3a54551
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:48.176265+00:00
-- url     : https://prove2.me/theorems/f2207071-5fd5-5092-ac93-22ea6e36d765
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign tile of card lt b6a5e3a54551: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign tile of card lt b6a5e3a5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign tile of card lt b6a5e3a54551 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign tile of card lt b6a5e3a54551 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTilesSign.lean#L204-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTilesSign.lean#L204-L324

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_31.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComboNotMemSpan
import Definitions.hex_ac.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSign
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
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.TileSign
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_tile_of_card_lt_b6a5e3a54551 [DecidableEq V] (P : ConvexCone ℚ V) (l : V →ₗ[ℚ] ℚ) (n : ℕ) :
    ∀ s : Finset V, (s.filter (fun v => l v ≠ 0)).card < n → LinearIndepOn ℚ id (s : Set V) → (s : Set V) ⊆ P →
      Tile (P : Set V) (SignConst l) (coneOn s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«TileSign».«tile_of_card_lt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_tile_of_card_lt_b6a5e3a54551
