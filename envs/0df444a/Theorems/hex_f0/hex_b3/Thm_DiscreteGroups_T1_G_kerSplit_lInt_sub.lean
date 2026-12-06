-- Prove2me | Theorems.hex_f0.hex_b3.Thm_DiscreteGroups_T1_G_kerSplit_lInt_sub
-- name    : DiscreteGroups.T1.G.kerSplit_lInt_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:12.155956+00:00
-- url     : https://prove2.me/theorems/f0b39a97-3d34-5d63-b228-da9220bfbba2
-- title:
--   G: ker Split l Int sub
-- statement:
--   The G construction uses the ker Split l Int sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/KerSplitLIntSub.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/KerSplitLIntSub.lean#L13-L17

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

theorem DiscreteGroups.T1.G.kerSplit_lInt_sub {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {ι : Type} [Fintype ι]
    (D : Dom E a b) (k₁ k₂ : H E a b → ι → Hs (ι := ι) D) (τ : ℝ)
    (U V : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (x : H E a b) :
    lInt D k₁ k₂ τ (U - V) x = lInt D k₁ k₂ τ U x - lInt D k₁ k₂ τ V x := by sorry
