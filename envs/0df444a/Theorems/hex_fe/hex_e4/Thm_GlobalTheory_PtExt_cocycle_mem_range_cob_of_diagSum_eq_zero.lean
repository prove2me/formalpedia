-- Prove2me | Theorems.hex_fe.hex_e4.Thm_GlobalTheory_PtExt_cocycle_mem_range_cob_of_diagSum_eq_zero
-- name    : GlobalTheory.PtExt.cocycle_mem_range_cob_of_diagSum_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:38:59.629223+00:00
-- url     : https://prove2.me/theorems/fee417b2-9455-5b7a-8f45-f34b1963bb59
-- title:
--   Pt Ext: cocycle mem range cob of diag Sum eq zero
-- statement:
--   The Pt Ext construction uses the cocycle mem range cob of diag Sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupCocycleMemCobRangeOfDiagonalSumZero.lean#L39-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupCocycleMemCobRangeOfDiagonalSumZero.lean#L39-L76

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_42.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneDiagSumEq
import Definitions.hex_5c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagSumPullTwo
import Definitions.hex_3c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleMemRangeCobOfPullbackMulByPow
import Definitions.hex_bd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupCocycleMemCobRangeOfDiagonalSumZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.cocycle_mem_range_cob_of_diagSum_eq_zero :
    ∀ (p : ℕ) [Fact p.Prime]  (R : Type) [CommRing R] (N : ℕ), (p : R) ^ N = 0 →
      ∀ (G : PDivGroup p R) (z : G.cocycles), diagSum R (G.A N) (p ^ N) (z.1 N) = 0 →
        z ∈ LinearMap.range G.cob := by sorry
