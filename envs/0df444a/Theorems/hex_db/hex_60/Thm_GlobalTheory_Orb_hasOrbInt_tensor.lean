-- Prove2me | Theorems.hex_db.hex_60.Thm_GlobalTheory_Orb_hasOrbInt_tensor
-- name    : GlobalTheory.Orb.hasOrbInt_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:13:22.210173+00:00
-- url     : https://prove2.me/theorems/db606028-3cea-5940-ba54-762c0247f503
-- title:
--   Orb: has Orb Int tensor
-- statement:
--   The Orb construction uses the has Orb Int tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L264-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L264-L290

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
open GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
  {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)} {μ : Measure (GAd σ J)} {γ : GAd σ J}
  {dta : ∀ w, Measure (cent (projArch σ J w γ))} {dtf : ∀ v, Measure (cent (proj σ J v γ))} {dt : Measure (cent γ)}
  {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}

theorem GlobalTheory.Orb.hasOrbInt_tensor (hμ : IsRestrictedProd σ J L μa μf μ) (hdt : IsCentProd L γ dta dtf dt)
    [∀ w, (dta w).IsMulRightInvariant] [∀ v, (dtf v).IsMulRightInvariant]
    (hfa : ∀ w, Continuous (fa w) ∧ HasCompactSupport (fa w)) (hff : IsFinFamily σ J L ff)
    (hK : ∀ᶠ v in cofinite, {x | x⁻¹ * proj σ J v γ * x ∈ stabLoc σ J L v} =
      (cent (proj σ J v γ) : Set (GLoc σ J v)) * (stabLoc σ J L v : Set (GLoc σ J v)))
    (ha : ∀ w, IsProperOrbit (cent (projArch σ J w γ)) (projArch σ J w γ) ∨
      ∃ c, HasOrbInt (μa w) (projArch σ J w γ) (dta w) (fa w) c)
    (hf : ∀ v, IsProperOrbit (cent (proj σ J v γ)) (proj σ J v γ) ∨
      ∃ c, HasOrbInt (μf v) (proj σ J v γ) (dtf v) (ff v) c) :
    dt.IsMulRightInvariant ∧
    (∀ w, HasOrbInt (μa w) (projArch σ J w γ) (dta w) (fa w) (orbInt (μa w) (projArch σ J w γ) (dta w) (fa w))) ∧
    (∀ v, HasOrbInt (μf v) (proj σ J v γ) (dtf v) (ff v) (orbInt (μf v) (proj σ J v γ) (dtf v) (ff v))) ∧
    (∀ᶠ v in cofinite, orbInt (μf v) (proj σ J v γ) (dtf v) (ff v) = 1) ∧
    HasOrbInt μ γ dt (tensor σ J fa ff) ((∏ w, orbInt (μa w) (projArch σ J w γ) (dta w) (fa w)) *
      ∏ᶠ v, orbInt (μf v) (proj σ J v γ) (dtf v) (ff v)) := by sorry
