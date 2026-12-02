-- Prove2me | Theorems.hex_f9.hex_51.Thm_CrystallineSemistableComparison_Onto_relInj_loc
-- name    : CrystallineSemistableComparison.Onto.relInj_loc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:01:01.058158+00:00
-- url     : https://prove2.me/theorems/f9510b6b-b23d-5b92-b211-37a724e88c9d
-- title:
--   Onto: rel Inj loc
-- statement:
--   The Onto construction uses the rel Inj loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L64-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/OptUCoverPre.lean#L64-L98

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.relInj_loc (hSL : SiteLaws) (hIso : IsoBij) (hCL : ChartLaws) (hCB : ChartBij)
    (K : Type) [Field K] [CharZero K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (i : W ⟶ Z) (π : Y ⟶ Z) (D : E.LineData Y) (d : ℕ) (hd : 0 < d) (B : Blow q i π D d) [DecidableEq (Option B.ι)]
    (hQ : Cosieve (On q i)) (hQ' : Cosieve (On (π ≫ q) (pullback.snd i π))) (S : Finset (Option B.ι)) (hS : S.Nonempty)
    (a : ℕ)
    (h : ∀ T, capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ optU B o)) S T →
      capU (fun o => inU q (optU B o)) S ((smS π rfl).G.obj T))
    (h' : ∀ T, On (π ≫ q) (pullback.snd i π) T → On q i ((smS π rfl).G.obj T)) (n : ℕ) :
    Function.Bijective ((pullRC π rfl a (U := capU (fun o => inU q (optU B o)) S)
      (U' := capU (fun o => inU (π ≫ q) (π ⁻¹ᵁ optU B o)) S) hQ hQ' h h').mapH n) := by sorry
