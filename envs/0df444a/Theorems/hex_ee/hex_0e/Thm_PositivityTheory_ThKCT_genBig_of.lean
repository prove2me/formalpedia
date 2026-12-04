-- Prove2me | Theorems.hex_ee.hex_0e.Thm_PositivityTheory_ThKCT_genBig_of
-- name    : PositivityTheory.ThKCT.genBig_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:17:13.701886+00:00
-- url     : https://prove2.me/theorems/ee0e6b4f-1cfe-5935-ab89-dd27fe5f22df
-- title:
--   Th KCT: gen Big of
-- statement:
--   The Th KCT construction uses the gen Big of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenAnisoOf.lean#L93-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/GenAnisoOf.lean#L93-L124

import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_2c.hex_c2.Def_Development_WeilBound_ThetaLifts_SmallCones_GenAnisoOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}

theorem PositivityTheory.ThKCT.genBig_of (hK : CTKernel) (hF : CTFub) (hA : ConeA) (hM : MixW) (hW : WeilConv) (hT : ThetaBasic) (hWi : Witt)
    (hG : GrpTop) (hE : EpsOf) : GenBig := by sorry
