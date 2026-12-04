-- Prove2me | Theorems.hex_fd.hex_62.Thm_PositivityTheory_KCo_exists_bound
-- name    : PositivityTheory.KCo.exists_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:57:59.776563+00:00
-- url     : https://prove2.me/theorems/fd62da08-48fb-57d4-a32e-d5c7800de82e
-- title:
--   KCo: exists bound
-- statement:
--   The KCo construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L203-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/PfSurj.lean#L203-L234

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}

theorem PositivityTheory.KCo.exists_bound {K : Set (Matrix (Fin n) (Fin d) k)} (hK : IsCompact K) (hU : ∀ Y ∈ K, LinearIndepOn k Y S) :
    ∃ L : Set (S → k), IsCompact L ∧ ∀ Y ∈ K, ∀ b, Y i = cmb S b Y → b ∈ L := by sorry
