-- Prove2me | solution 1 for Couret.InterIA.Catalogue.Affine.two_translated_affine_form
-- status  : ACCEPTED   (prove)
-- author  : @alexcour
-- created : 2026-11-08T19:45:08.012419+00:00
-- url     : https://prove2.me/submissions/b73fafbd-1d28-4e40-badc-2be1f10fc38d

import Definitions.hex_89.hex_54.Def_Couret_AffineSupportForms_4a272694daca
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_64.hex_64.Thm_Couret_InterIA_Catalogue_Affine_cyclic_step_unit_normalisation
import Theorems.hex_55.hex_69.Thm_Couret_InterIA_Catalogue_Affine_two_lift_step_order
import Definitions.hex_06.hex_ba.Def_Couret_OrbitLiftTranslation_2f31fa3b99fa

set_option autoImplicit false
namespace Couret.InterIA.Catalogue.Affine
open Finset Couret.InterIA.Catalogue.Lifts





theorem affine_image_of_translation (n : ℕ) (S : Finset (ZMod n)) (v : ZMod n) (u : (ZMod n)ˣ) :
    (S.image (fun z => z+v)).image (fun z => (u : ZMod n)*z)=
      S.image (fun z => (u : ZMod n)*z+(u : ZMod n)*v) := by
  rw [image_image]
  apply Finset.image_congr
  intro z hz
  change (u : ZMod n)*(z+v)=(u : ZMod n)*z+(u : ZMod n)*v
  ring

theorem p2m_local_two_translated_affine_form (m : ℕ) (hm : 0 < m) (S T : Finset (ZMod (2*m)))
    (h : TwoTranslated m S T) : TwoAffineForm m S T := by
  obtain ⟨v,x,r,hr,hS,hT⟩ := h
  obtain ⟨q,hq,hN,u,hu⟩ := cyclic_step_unit_normalisation (2*m) (by omega) r 4 (two_lift_step_order m hm r hr)
  let w : ZMod (2*m) := ↑(u⁻¹)
  have hq' : w*r=(q : ZMod (2*m)) := by dsimp [w]; rw [hu,← mul_assoc]; simp
  have hs : ∀ k : ℕ, w*(k • r)=k • (q : ZMod (2*m)) := by
    intro k
    rw [nsmul_eq_mul,nsmul_eq_mul]
    calc w*((k : ZMod (2*m))*r)=(k : ZMod (2*m))*(w*r) := by ring
         _=(k : ZMod (2*m))*(q : ZMod (2*m)) := by rw [hq']
  refine ⟨q,hq,hN,u⁻¹,w*v,w*x,?_,?_⟩
  · calc
      S.image (fun z => w*z+w*v)=(S.image (fun z => z+v)).image (fun z => w*z) :=
        (affine_image_of_translation (2*m) S v (u⁻¹)).symm
      _={0,(q : ZMod (2*m)),w*x,w*x+2 • (q : ZMod (2*m))} := by
        rw [hS]
        simp only [image_insert,image_singleton,mul_zero,mul_add,hq',hs]
  · calc
      T.image (fun z => w*z+w*v)=(T.image (fun z => z+v)).image (fun z => w*z) :=
        (affine_image_of_translation (2*m) T v (u⁻¹)).symm
      _={0,(q : ZMod (2*m)),w*x+q,w*x+3 • (q : ZMod (2*m))} := by
        rw [hT]
        simp only [image_insert,image_singleton,mul_zero,mul_add,hq',hs]



end Couret.InterIA.Catalogue.Affine

theorem solution : ∀ (m : Nat),
  @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m →
    ∀
      (S T :
        Finset.{0}
          (ZMod
            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
              (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) m))),
      Couret.InterIA.Catalogue.Lifts.TwoTranslated m S T → Couret.InterIA.Catalogue.Affine.TwoAffineForm m S T := @_root_.Couret.InterIA.Catalogue.Affine.p2m_local_two_translated_affine_form

