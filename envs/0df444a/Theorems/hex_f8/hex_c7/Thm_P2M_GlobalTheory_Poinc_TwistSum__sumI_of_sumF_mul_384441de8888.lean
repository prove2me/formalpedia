-- Prove2me | Theorems.hex_f8.hex_c7.Thm_P2M_GlobalTheory_Poinc_TwistSum__sumI_of_sumF_mul_384441de8888
-- name    : P2M_GlobalTheory_Poinc_TwistSum__sumI_of_sumF_mul_384441de8888
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:20:31.335235+00:00
-- url     : https://prove2.me/theorems/f8c7218d-afe8-5121-9dbd-56669781b78b
-- title:
--   P2 M Global Theory Poinc Twist Sum  sum I of sum F mul 384441de8888: P2 M Global Theory Poinc Twist Sum  sum I of sum F mul 384441de8888
-- statement:
--   The P2 M Global Theory Poinc Twist Sum  sum I of sum F mul 384441de8888 construction uses the P2 M Global Theory Poinc Twist Sum  sum I of sum F mul 384441de8888 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumIOfSumFMul.lean#L17-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumIOfSumFMul.lean#L17-L61

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumIOfSumFMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TwistSum₂

theorem P2M_GlobalTheory_Poinc_TwistSum__sumI_of_sumF_mul_384441de8888 {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] [IsNoetherianRing V] {Ix : Type}
    (y : Ix → V) (v : V) (d : FractionRing V) (hd : d ≠ 0)
    (h : SumF (maximalIdeal V) (FractionRing V) (fun i => algebraMap V (FractionRing V) (y i) * d)
      (algebraMap V (FractionRing V) v * d)) :
    SumI (maximalIdeal V) y v := by sorry

alias «GlobalTheory».«Poinc».«TwistSum₂».«sumI_of_sumF_mul» := P2M_GlobalTheory_Poinc_TwistSum__sumI_of_sumF_mul_384441de8888
