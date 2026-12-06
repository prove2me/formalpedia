-- Prove2me | Theorems.hex_f7.hex_f8.Thm_PositivityTheory_Rg_BcB_F_RS_LeafModule_core
-- name    : PositivityTheory.Rg.BcB.F.RS.LeafModule.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:30:55.20919+00:00
-- url     : https://prove2.me/theorems/f7f89317-126b-5d56-a2ff-651e84fe59bc
-- title:
--   Leaf Module: core
-- statement:
--   The Leaf Module construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/LeafSeparation/PSepOfIso.lean#L7-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/LeafSeparation/PSepOfIso.lean#L7-L104

import Definitions.hex_7e.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_SepOfIso
import Definitions.hex_b8.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_PSepOfIso
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.RS.LeafModule

theorem PositivityTheory.Rg.BcB.F.RS.LeafModule.core {G : Type} [Group G] {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ G W) (σ : Representation ℂ G U) (hσ : σ.IsIrreducible)
    (hW : ∀ y : W, y ∈ ⨆ F : {F : U →ₗ[ℂ] W // ∀ g v, F (σ g v) = τ g (F v)}, LinearMap.range F.1)
    (x : W) (hx : x ≠ 0) : ∃ L : W →ₗ[ℂ] U, (∀ g y, L (τ g y) = σ g (L y)) ∧ L x ≠ 0 := by sorry
