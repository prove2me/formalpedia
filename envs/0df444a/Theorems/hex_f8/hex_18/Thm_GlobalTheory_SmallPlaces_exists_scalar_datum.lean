-- Prove2me | Theorems.hex_f8.hex_18.Thm_GlobalTheory_SmallPlaces_exists_scalar_datum
-- name    : GlobalTheory.SmallPlaces.exists_scalar_datum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:39:39.494817+00:00
-- url     : https://prove2.me/theorems/f8187fb6-73c9-5a12-b8f8-89101e75124a
-- title:
--   Small Places: exists scalar datum
-- statement:
--   The Small Places construction uses the exists scalar datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsScalarFiniteTensorEqDatumSmallModel.lean#L409-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsScalarFiniteTensorEqDatumSmallModel.lean#L409-L531

import Mathlib
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPtSSubset
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulOfMapsInlMemS
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HTensMixHalfS
import Definitions.hex_3e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtWAtPlSelf
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_c5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdeleSupportedAtFinitePlaceOfSupportedAt
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesSplitIdempotentSumStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarFiniteTensorEqDatumSmallModel
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5c.hex_a7.Thm_GlobalTheory_BigDat_atPl_one_mul
import Theorems.hex_0c.hex_e7.Thm_GlobalTheory_BigDat_atW_atPl_ne
import Theorems.hex_34.hex_51.Thm_GlobalTheory_BigDat_atW_atPl_self
import Theorems.hex_59.hex_7c.Thm_GlobalTheory_BigDat_isHalf_smul_self
import Theorems.hex_89.hex_16.Thm_GlobalTheory_BigDat_map_atW_smul
import Theorems.hex_8c.hex_9c.Thm_GlobalTheory_BigDat_map_infPart_of_isHalf
import Theorems.hex_fa.hex_dc.Thm_GlobalTheory_BigDat_smul_eq_zero_of_isHalf
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_BigDat_smul_of_isHalf
import Theorems.hex_1d.hex_c2.Thm_GlobalTheory_BigDat_symplO_cA_smul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d8.hex_e6.Thm_P2M_GlobalTheory_BigDat_symplO_zero_right__50f92a2cf7ed
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
open GlobalTheory.SmallDat
open GlobalTheory.BigDat (atW atW_atPl_self atW_atPl_ne atPl_one_mul map_atW_smul symplO_cA_smul symplO_zero_right' isHalf_smul_self
  smul_of_isHalf smul_eq_zero_of_isHalf map_infPart_of_isHalf)
open GlobalTheory.BigDat.GraphHeis
noncomputable section
open GlobalTheory GlobalTheory.SmallPlaces
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
set_option maxHeartbeats 1600000

theorem GlobalTheory.SmallPlaces.exists_scalar_datum : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T} (hL : L.Is μ₀) (W : G.Weil) (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m) (M : Vol G) (hst : SquareStanding G t) (e : Num G i j) (Bs : Base D.host.F D.host.E) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j) (X : Chars D.host.F D.host.E)
    (om : Rep D.sp.cm.sig Γ.V Γ.W) (om' : Rep D.sp.cm.sig Γ.V' Γ.W) (h : IsTripleOf W M t i j e Bs Γ X), IsTriple Bs Γ X om om' → IsDoublyCompatible t i j e Bs Γ X →
    ∀ f₀, IsDatumB (t := t) W e Γ (Finsupp.single (((), ρ.vT i j), ρ.vX i j) 1) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ Γ.M'.vac) →
    ∀ ι : ∀ w : Pl D.host.E, ((Fin (spW₁ G i j).rank × Fin ((spW G i j).rank + (spW₁ G i j).rank) → Fv D.host.F (w.under (𝓞 D.host.F))) → ℂ) →ₗ[ℂ]
      (Matrix (Fin ((locGrid G t w).rank (i, j))) ((locGrid G t w).Cols i j) (Kw w) → ℂ),
    (∀ w ∈ locPl G t, IsLagrModel Γ.M' W.ψ (w.under (𝓞 D.host.F)) (mixHalfS e (atPl w 1)) (mixHalfS e (cA D (atPl w 1))) (mixCoS B t e w) (ι w)) →
    ∃ s : ℂ, s ≠ 0 ∧ ∀ ε, IsIdemSum ε (locPl G t) → ∀ (n : Pl D.host.E → ℕ) Ψ (τ : TotT G (routeSmall t i j)),
      (∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (Ψ w)) →
      HasLocal B t ε (X := (i, j + 1)) (M := (i, j)) (Y := (i + 1, j)) ⟨i.2.le, j.2⟩ ⟨i.2.le, j.2.le⟩ ⟨i.2, j.2.le⟩
        (IsLocVec W (.mu t i j) ε (ρ.vT i j)) (IsLocVec W (.chi i j) ε (ρ.vX i j)) τ Ψ →
      ∀ φ, IsFinPart Γ.M' X.T φ → (∀ w ∈ locPl G t, ι w (φ (w.under (𝓞 D.host.F))) = Ψ w) →
        IsDatumB W e Γ τ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (s • f₀) φ) := by sorry
