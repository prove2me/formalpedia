-- Prove2me | Theorems.hex_ea.hex_f3.Thm_GlobalTheory_OpenOmega_one_left
-- name    : GlobalTheory.OpenOmega.one_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:20:45.225966+00:00
-- url     : https://prove2.me/theorems/eaf30733-6210-53c2-a0ec-f75a5c8f0fea
-- title:
--   Open Omega: one left
-- statement:
--   The Open Omega construction uses the one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsSurjectiveOpenNearZero.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointsSurjectiveOpenNearZero.lean#L34-L40

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsSurjectiveOpenNearZero
import Theorems.hex_ad.hex_96.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_one_left
import Theorems.hex_6f.hex_7e.Thm_GlobalTheory_DensePol_one_left
import Theorems.hex_74.hex_ba.Thm_GlobalTheory_LocLift_one_left
import Theorems.hex_66.hex_84.Thm_GlobalTheory_NormTheta_one_left
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_PowUnif_one_left
import Theorems.hex_f9.hex_3b.Thm_GlobalTheory_QuotTriple_one_left
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_TorsFrameInt_one_left
import Theorems.hex_88.hex_83.Thm_GlobalTheory_TorsFrame_one_left
import Theorems.hex_a3.hex_84.Thm_GlobalTheory_UT_PullMul_one_left
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_ZH_TorsFrame_one_left
import Theorems.hex_34.hex_62.Thm_GlobalTheory_ZM_NearBuild_Fibre_one_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega

theorem GlobalTheory.OpenOmega.one_left {R : Type} [CommRing R] (G : Over (Sp R)) [GrpObj G] :
    (1 : SpAlg R R ⟶ G).left = η[G].left := by sorry
