-- Prove2me | Theorems.hex_f0.hex_09.Thm_DiscreteGroups_sglob_DzType_Kon_simple_of_isIrr
-- name    : DiscreteGroups.sglob.DzType.Kon.simple_of_isIrr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:02.943488+00:00
-- url     : https://prove2.me/theorems/f0090745-7e10-5f50-9b18-b2fd8ec8c623
-- title:
--   Kon: simple of is Irr
-- statement:
--   The Kon construction uses the simple of is Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKSchur.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKSchur.lean#L12-L15

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_46.hex_ed.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {G : Type} [Group G] [Fintype G]

theorem DiscreteGroups.sglob.DzType.Kon.simple_of_isIrr (τ : FDRep ℂ G) (h : GlobalTheory.GLq.IsIrr τ.character) : Simple τ := by sorry
