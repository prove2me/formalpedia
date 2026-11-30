-- Prove2me | Theorems.hex_ed.hex_e3.Thm_GlobalTheory_Pass_LocDirect_isSubFam_of_isSubSumOf
-- name    : GlobalTheory.Pass.LocDirect.isSubFam_of_isSubSumOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:13:26.931133+00:00
-- url     : https://prove2.me/theorems/ede3676b-d14f-52b7-b835-e957b151313d
-- title:
--   Loc Direct: is Sub Fam of is Sub Sum Of
-- statement:
--   The Loc Direct construction uses the is Sub Fam of is Sub Sum Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllOfBlochKatoLiftingFamilyAtPlace.lean#L73-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllOfBlochKatoLiftingFamilyAtPlace.lean#L73-L110

import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_35.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfBlochKatoLiftingFamilyAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDirect
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))

theorem GlobalTheory.Pass.LocDirect.isSubFam_of_isSubSumOf (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (Xs : Set (D.nd.X i))
    {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hSub : SubTw i r Xs M)
    (hM : Continuous fun g => M g) {a : ℕ} (x : Fin a → D.nd.X i) (hx : ∀ j, x j ∈ Xs)
    (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
    (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
    (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
      (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
    (Wr : GRep (Br.G D.nbr i w hw) ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) (Br.OLL D.nbr i w hw))
    (h : BlochKatoDuality.IsSubSumOf Wr.ρ (Xgrep i w hw r x hc Y hst).ρ (ModuleGaloisRepresentation i w hw M hM).ρ) :
    IsSubFam (fun x : ↥Xs => Br.loc D.nbr i w hw (rTwO D.nd i r x)) Wr := by sorry
