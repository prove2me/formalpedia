-- Prove2me | Theorems.hex_ea.hex_93.Thm_GlobalTheory_HeatConn_Comm_spMap_fst_alg
-- name    : GlobalTheory.HeatConn.Comm.spMap_fst_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:03:35.165571+00:00
-- url     : https://prove2.me/theorems/ea93ee78-1205-512e-bc25-c855992b8bd1
-- title:
--   Comm: sp Map fst alg
-- statement:
--   The Comm construction uses the sp Map fst alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPullbackIdentificationDerivationCommutesTrans.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPullbackIdentificationDerivationCommutesTrans.lean#L52-L58

import Mathlib
import Definitions.hex_10.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkDerField
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_bb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPullbackIdentificationDerivationCommutesTrans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9e.hex_b7.Thm_GlobalTheory_KS_DlogPol_gs_pbT
import Theorems.hex_17.hex_2d.Thm_GlobalTheory_KS_DlogPol_gs_sub
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_d1.hex_1d.Thm_GlobalTheory_LinDescent_gs_sub
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_PushInv_gs_sub
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_SectionKernel_gs_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeatConn
set_option autoImplicit false
noncomputable section
open GlobalTheory.KS.DlogPol (gs_pbT gs_sub)
open GlobalTheory GlobalTheory.HeatConn GlobalTheory.HeatConn.Comm

theorem GlobalTheory.HeatConn.Comm.spMap_fst_alg (k : Type) [Field k] :
    spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ spMap (algebraMap k (DualNumber k)) = 𝟙 _ := by sorry
