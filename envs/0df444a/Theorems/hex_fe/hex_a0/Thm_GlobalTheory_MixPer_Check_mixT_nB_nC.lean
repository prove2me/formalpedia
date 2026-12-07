-- Prove2me | Theorems.hex_fe.hex_a0.Thm_GlobalTheory_MixPer_Check_mixT_nB_nC
-- name    : GlobalTheory.MixPer.Check.mixT_nB_nC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:50:14.822401+00:00
-- url     : https://prove2.me/theorems/fea03756-11a0-52a0-92e5-11eb59218787
-- title:
--   Check: mix T n B n C
-- statement:
--   The Check construction uses the mix T n B n C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L220-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L220-L228

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}

theorem GlobalTheory.MixPer.Check.mixT_nB_nC {ψ : AddChar (AF D.host.F) ℂ} {S T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ)
    {μ : Measure (Mx D ρ S.rank)} {𝓕 : Set (Mx D ρ S.rank)} (hμ : IsCovolOne (ratMx D ρ S.rank) μ 𝓕)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (b : Mx D ρ T₀.rank) (c : skewA D ρ) (y : Mx D S.rank ρ) :
    d.mixT S ψ μ 𝓕 (fun w => f (mt T (d.nB b * d.nC c)⁻¹ ⬝ w)) y =
      jacT ψ d S y (d.nB b * d.nC c) (d.mixT S ψ μ 𝓕 f y) := by sorry
