-- Prove2me | Theorems.hex_eb.hex_f4.Thm_GlobalTheory_T_liftAll_of_blochKatoLiftingFamilyAtPlace
-- name    : GlobalTheory.T.liftAll_of_blochKatoLiftingFamilyAtPlace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:43:15.812732+00:00
-- url     : https://prove2.me/theorems/ebf4ee77-e214-5191-8f57-7335b0e2b794
-- title:
--   T: lift All of bloch Kato Lifting Family At Place
-- statement:
--   The T construction uses the lift All of bloch Kato Lifting Family At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllOfBlochKatoLiftingFamilyAtPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftAllOfBlochKatoLiftingFamilyAtPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_35.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfBlochKatoLiftingFamilyAtPlace
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_ce.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfBlochKatoLiftingFamilyAtPlaceStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.liftAll_of_blochKatoLiftingFamilyAtPlace : ∀ (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → ∀ (Xs : Set (D.nd.X i)) (e : ℕ), LiftFamW i w hw (fun x : ↥Xs => rTwO D.nd i r x) e → ∀ {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)), SubTw i r Xs M → ∀ (hM : Continuous fun g => M g) (a : ℕ) (x : Fin a → D.nd.X i), (∀ j, x j ∈ Xs) → ∀ (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g) (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i)) (hst : (∀ γ : GE D.nd, ∀ y ∈ Y, (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)), BlochKatoDuality.LiftAll (Br.PD D.loc D.nbr i w hw) (GlobalTheory.Pass.LocDirect.Xgrep i w hw r x hc Y hst) (GlobalTheory.Pass.LocDirect.ModuleGaloisRepresentation i w hw M hM) e := by sorry
