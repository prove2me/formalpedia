-- Prove2me | Theorems.hex_f1.hex_a6.Thm_P2M_DiscreteGroups_T1_G_Dcy_countable_ratH__feb3b5349f43
-- name    : P2M_DiscreteGroups_T1_G_Dcy_countable_ratH__feb3b5349f43
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:02:31.021006+00:00
-- url     : https://prove2.me/theorems/f1a651b0-77eb-53de-b9d4-3681474f8f78
-- title:
--   P2 M Discrete Groups T1 G Dcy countable rat H  feb3b5349f43: P2 M Discrete Groups T1 G Dcy countable rat H  feb3b5349f43
-- statement:
--   The P2 M Discrete Groups T1 G Dcy countable rat H  feb3b5349f43 construction uses the P2 M Discrete Groups T1 G Dcy countable rat H  feb3b5349f43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L43-L47

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_DiscreteGroups_T1_G_Dcy_countable_ratH__feb3b5349f43 : Countable (ratH E n 0) := by sorry

alias «DiscreteGroups».«T1».«G».«Dcy».«countable_ratH'» := P2M_DiscreteGroups_T1_G_Dcy_countable_ratH__feb3b5349f43
