-- Prove2me | Theorems.hex_e6.hex_ed.Thm_GlobalTheory_UseLoc_Cases_partW
-- name    : GlobalTheory.UseLoc.Cases.partW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:09:24.650005+00:00
-- url     : https://prove2.me/theorems/e6edbc6d-5bfc-5751-b04c-5eeb1ee68f75
-- title:
--   Cases: part W
-- statement:
--   The Cases construction uses the part W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedEnlargementCutCocyclesBlochKato.lean#L25-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedEnlargementCutCocyclesBlochKato.lean#L25-L55

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_5d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLambdaPowerTorsionFieldModIntStatement
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocyclesLocallyConstantKilledByUniformiserPow
import Definitions.hex_ba.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralTensorTorsionCocycleOfTorsionLocalStatement
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedCharacterCocycleOfTorsionLocalCocycStatement
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentationOfIntegralMatricesEqInvTwistedCharStatement
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBlochKatoReadOfTensorSelmerAddCoboundaryStatement
import Definitions.hex_67.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCoboundaryReadOfTwistedCharacterCoboundaryStatement
import Definitions.hex_ee.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedReadOfTrivialTwistCoboundaryOnSubgroStatement
import Definitions.hex_ba.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleExtensionTwistedWeilCoefficientsAdmissibl
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleExtensionConductorTwistedCharacterAdmissi
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedEnlargementCutCocyclesBlochKato
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass
  GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases
set_option maxHeartbeats 8000000

theorem GlobalTheory.UseLoc.Cases.partW : ∀ (D : D7) (HW : HWOf D.loc) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
    (π : D.nd.X i) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hA : CaseA (D.nbr i w hw).Kw C.LL) (lam : ↥(OL C.LL)), Irreducible lam →
    ∀ (θ : Br.G D.nbr i w hw →* (↥(OL C.LL))ˣ)
      (h w' η : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → ℕ)
      (typ : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → Bool)
      (U : ZMod (finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) → Multiset ℤ),
    tableLineDegreeTwo.TopCore (Br.PD D.loc D.nbr i w hw) (embC HW C hA) lam (IK (D.nbr i w hw).Kw) → 5 ≤ D.nd.l i →
    SetC HW r ρ π C hA lam θ h w' η typ U → GoodR D.nd i r → π ∈ D.nd.Z i → TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π →
    TruncatedSeriesCountingIdentities.FamilyContinuous i r →

    ∀ z ∈ cutCoc i w hw r Set.univ (WpO D.nd i ρ π),
      (fun g => liftQ C.le D.R.r (z g)) ∈ HfD (Br.PD D.loc D.nbr i w hw) (latC C (locOC C (WpO D.nd i ρ π))) := by sorry
