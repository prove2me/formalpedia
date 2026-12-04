-- Prove2me | Theorems.hex_e5.hex_1b.Thm_GlobalTheory_OccRowVec_exists_ne_zero_ann
-- name    : GlobalTheory.OccRowVec.exists_ne_zero_ann
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:16.406481+00:00
-- url     : https://prove2.me/theorems/e51bfa54-1968-546d-b27e-c69bb9f595e6
-- title:
--   Occ Row Vec: exists ne zero ann
-- statement:
--   The Occ Row Vec construction uses the exists ne zero ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodFixedVectorOfTypeOccurringInRows.lean#L24-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodFixedVectorOfTypeOccurringInRows.lean#L24-L113

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_e7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFixedVectorOfTypeOccurringInRows
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory GlobalTheory.OccRowVec
open Representation

theorem GlobalTheory.OccRowVec.exists_ne_zero_ann {G : Type} [Group G] {S A : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup A] [Module ℂ A]
    (σ : Representation ℂ G S) (ρ : Representation ℂ G A)
    (hirr : ∀ W : Submodule ℂ S, (∀ g, ∀ x ∈ W, σ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    {ι : Type} [Fintype ι] (Φ : ι → S →ₗ[ℂ] A) (hΦ : ∀ i g x, Φ i (σ g x) = ρ g (Φ i x))
    {U : A} (hU : U ∈ ⨆ i, LinearMap.range (Φ i)) (hU0 : U ≠ 0) :
    ∃ v : S, v ≠ 0 ∧ ∀ x : MonoidAlgebra ℂ G, ρ.asAlgebraHom x U = 0 → σ.asAlgebraHom x v = 0 := by sorry
