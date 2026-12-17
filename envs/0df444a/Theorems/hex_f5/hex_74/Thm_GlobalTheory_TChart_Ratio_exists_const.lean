-- Prove2me | Theorems.hex_f5.hex_74.Thm_GlobalTheory_TChart_Ratio_exists_const
-- name    : GlobalTheory.TChart.Ratio.exists_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:40:14.773958+00:00
-- url     : https://prove2.me/theorems/f574448d-43b2-5605-a05f-b45245899bd0
-- title:
--   Ratio: exists const
-- statement:
--   The Ratio construction uses the exists const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalisedIsoPulledBackPeriodRelation.lean#L198-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalisedIsoPulledBackPeriodRelation.lean#L198-L213

import Mathlib
import Definitions.hex_69.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRel
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedIsoPulledBackPeriodRelation
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_64.hex_ec.Thm_GlobalTheory_QkPairing_exists_const
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_QuotCoord_exists_const
import Theorems.hex_24.hex_05.Thm_GlobalTheory_RigidLinearisation_exists_const
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_SS_OrdTwist_exists_const
import Theorems.hex_15.hex_93.Thm_GlobalTheory_SemiRigid_exists_const
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_WeightGen_exists_const
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const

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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TChart GlobalTheory.TChart.Ratio

theorem GlobalTheory.TChart.Ratio.exists_const {K : Type} [Field K] (z : Sp K) (s : ((Sp K).presheaf.stalk z)ˣ) :
    ∃ k : Kˣ, gm (𝟙 (Sp K)) z ⊤ (unitOn k) = s := by sorry
