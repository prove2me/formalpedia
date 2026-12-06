-- Prove2me | Theorems.hex_f6.hex_76.Thm_DiscreteGroups_T1_G_kerSplit
-- name    : DiscreteGroups.T1.G.kerSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:51.483187+00:00
-- url     : https://prove2.me/theorems/f676a8eb-8d76-56bd-a042-a253ae75c68f
-- title:
--   G: ker Split
-- statement:
--   The G construction uses the ker Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/KerSplitLIntSub.lean#L19-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/KerSplitLIntSub.lean#L19-L59

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_51.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_KerSplitLIntSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH

theorem DiscreteGroups.T1.G.kerSplit : KerSplit := by sorry
