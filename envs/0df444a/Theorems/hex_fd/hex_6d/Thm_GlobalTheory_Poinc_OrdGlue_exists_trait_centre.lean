-- Prove2me | Theorems.hex_fd.hex_6d.Thm_GlobalTheory_Poinc_OrdGlue_exists_trait_centre
-- name    : GlobalTheory.Poinc.OrdGlue.exists_trait_centre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T04:01:54.703854+00:00
-- url     : https://prove2.me/theorems/fd6d58c8-1d85-54db-abe6-ac400b63244c
-- title:
--   Ord Glue: exists trait centre
-- statement:
--   The Ord Glue construction uses the exists trait centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelCartierDivisorThetaSetup.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelCartierDivisorThetaSetup.lean#L69-L77

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_46.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocTuplesThetaOfAdm
import Definitions.hex_ab.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierOfOrders
import Definitions.hex_5f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallCompleteDvrDominating
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_f6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleProjectiveThetaModelOverModelStatement
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonCharacterLatticeOfGoodReductionTraitStatement
import Definitions.hex_4b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitModuliOfStalkCompleteDVRStatement
import Definitions.hex_26.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitOrdersEffectiveCartierExtendFromGenericStatement
import Definitions.hex_97.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelCartierDivisorThetaSetup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.OrdGlue
variable {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] {M : RatModel o' Ω}
variable {g n : ℕ} {o : Type} [CommRing o] {ζ : o} {F : SFam g n ζ}

theorem GlobalTheory.Poinc.OrdGlue.exists_trait_centre [ArithBase o' Ω] (y₀ : Sp Ω ⟶ F.X) (x : M.Z) :
    ∃ (T : Trait F) (ξ : Sp T.V ⟶ M.Z) (γ : Ω →+* FractionRing T.V),
      ξ (closedPoint T.V) = x ∧ jK T.V ≫ ξ = spMap γ ≫ M.pt ∧ T.y = spMap γ ≫ y₀ := by sorry
