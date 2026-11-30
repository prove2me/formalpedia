-- Prove2me | Theorems.hex_ff.hex_51.Thm_GlobalTheory_Pass_LocPush_phiY_toX
-- name    : GlobalTheory.Pass.LocPush.phiY_toX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:09:46.470523+00:00
-- url     : https://prove2.me/theorems/ff51f485-a711-52ef-b2f1-1330f0753c8a
-- title:
--   Loc Push: phi Y to X
-- statement:
--   The Loc Push construction uses the phi Y to X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PushoutsMemSpanLocalSelmerPushouts.lean#L142-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PushoutsMemSpanLocalSelmerPushouts.lean#L142-L148

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts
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
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocPush
open GlobalTheory.Pass.LocDirect
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
  (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
  (hY : Y.FG) {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous fun g => M g)

theorem GlobalTheory.Pass.LocPush.phiY_toX (φ : ↥Y →ₗ[D.nd.O i] KOG (D.nd.O i) k) (y : ↥Y)
    (h : toX i w hw r x hc Y hst y ∈ (latY i w hw r x hc Y hst hY).T) :
    phiY i w hw r x hc Y hst hY M hM φ ⟨_, h⟩ = Br.phi (D.nbr i w hw) k (φ y) := by sorry
