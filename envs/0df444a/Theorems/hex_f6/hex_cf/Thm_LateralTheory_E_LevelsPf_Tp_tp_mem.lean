-- Prove2me | Theorems.hex_f6.hex_cf.Thm_LateralTheory_E_LevelsPf_Tp_tp_mem
-- name    : LateralTheory.E.LevelsPf.Tp.tp_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:47:52.814555+00:00
-- url     : https://prove2.me/theorems/f6cfe486-81c0-576a-8cea-b75b81171fc7
-- title:
--   Tp: tp mem
-- statement:
--   The Tp construction uses the tp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/CechLevelIso.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/CechLevelIso.lean#L12-L17

import Definitions.hex_75.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration
import Definitions.hex_53.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_CechLevelIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.TruncCokPf Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf LateralTheory.E.LevelsPf.Tp

theorem LateralTheory.E.LevelsPf.Tp.tp_mem {A D E : CommRingCat.{0}} (d : A ⟶ D) (e : D ⟶ E) (P : ∀ C : CommRingCat.{0}, (A ⟶ C) → Prop)
    (hP : PushClosed P) (hD : P D d) (hE : P E (d ≫ e)) : ∀ p, P (tp e p).1 (d ≫ (tp e p).2)
  := by sorry
