-- Prove2me | Theorems.hex_e3.hex_f3.Thm_GlobalTheory_DiagLoc_maximalIdeal_eq_span
-- name    : GlobalTheory.DiagLoc.maximalIdeal_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:22:31.301858+00:00
-- url     : https://prove2.me/theorems/e3f34da9-611d-5047-86fe-da2540bd2392
-- title:
--   Diag Loc: maximal Ideal eq span
-- statement:
--   The Diag Loc construction uses the maximal Ideal eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphLocalRingRegularParamsAndDim.lean#L50-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphLocalRingRegularParamsAndDim.lean#L50-L93

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalization
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulKerMemSpanTrBasisDiff
import Definitions.hex_7f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimAddEqOfTrBasis
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegComplexBaseChangeEqStatement
import Definitions.hex_0a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphLocalRingRegularParamsAndDim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_53.hex_f7.Thm_GlobalTheory_PrimeElement_maximalIdeal_eq_span
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DiagLoc
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
  (L : Type) [Field L] [Algebra (K ⊗[ℂ] κ') L] [IsFractionRing (K ⊗[ℂ] κ') L]

theorem GlobalTheory.DiagLoc.maximalIdeal_eq_span (σ : K →ₐ[ℂ] κ') (n : ℕ) (x : Fin n → K)
    [Algebra.EssFiniteType ℂ K] (hx : TrBasis (algebraMap ℂ K) x) :
    IsLocalRing.maximalIdeal (loc L σ) =
      Ideal.span (Set.range fun i => toLoc L σ (x i ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] σ (x i))) := by sorry
