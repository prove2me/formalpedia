-- Prove2me | Theorems.hex_e3.hex_0e.Thm_GlobalTheory_PrincipalPolPairing_exists_pairing
-- name    : GlobalTheory.PrincipalPolPairing.exists_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:45:48.438366+00:00
-- url     : https://prove2.me/theorems/e30e02d0-f423-54c7-a757-4694a31ce465
-- title:
--   Principal Pol Pairing: exists pairing
-- statement:
--   The Principal Pol Pairing construction uses the exists pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfFibres.lean#L221-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubsingletonOfFibres.lean#L221-L236

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIff
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_9a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDualOfAffinePairing
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_74.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEllipticCurveIsPureHodgeEndomorphismBaseChange
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_07.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfFibres
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_28.hex_f8.Thm_GlobalTheory_TorsionGalois_exists_pairing
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open Module TensorProduct GlobalTheory.DeRham
open GlobalTheory GlobalTheory.PrincipalPolPairing
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.CatCoh GlobalTheory.Cris
open GlobalTheory.Published GlobalTheory.Published.AbelianDeRham GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase GlobalTheory.DeRhamSheaf
open Limits (pullback)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {g : ℕ}

theorem GlobalTheory.PrincipalPolPairing.exists_pairing (H : AbelianDeRham) (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    {P : LB (A ⊗ A).left} (hP : P.IsLB) (hc : IsPrincipalPol A (cls P hP)) :
    ∃ (φ : HdR A →ₗ[R] HdR A →ₗ[R] R) (b : primDR A →ₗ[R] primDR A →ₗ[R] R),
      IsCorrForm (dp0 R) (𝟙 _) A A P φ ∧ φ.IsPerfPair ∧ b.IsPerfPair ∧ (∀ s y, φ (b s) y = y s) ∧
      ∀ s ∈ PrimitiveSubmodule A, ∀ t ∈ PrimitiveSubmodule A, b s t = 0 := by sorry
