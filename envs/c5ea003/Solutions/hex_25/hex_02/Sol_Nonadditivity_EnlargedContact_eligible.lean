-- Prove2me | solution 1 for Nonadditivity.EnlargedContact.eligible
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:19:38.771713+00:00
-- url     : https://prove2.me/submissions/b2430d4e-c7b1-4466-b2a0-e08b6269dd8d

import Definitions.hex_12.hex_9e.Def_CapacityGap_SprinkledMask
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Theorems.hex_b3.hex_4e.Thm_Nonadditivity_MaskDerivative_eligible_slope

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]









private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, Nonadditivity.MaskDerivative.omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : Nonadditivity.MaskDerivative.omitWeight p i (form x a) = Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * Nonadditivity.MaskDerivative.omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change Nonadditivity.MaskDerivative.omitWeight p i (form true a) * _ * _ + Nonadditivity.MaskDerivative.omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)







end
end Nonadditivity.MaskDerivative

/-! Two independent mask draws with a core completed after the first draw.
Both the near-contact gain and the enlarged singleton cost retain uniform
finite bounds in the number of original tensor coordinates. -/
noncomputable section
namespace Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool



theorem join_update (b c : Mask) (i : Fin m) (v : Bool) :
    joinMask b (Function.update c i v) = Function.update (joinMask b c) i (b i || v) := by
  funext j
  by_cases h : j=i
  · subst j; simp [joinMask]
  · simp [joinMask,h,Function.update_of_ne]















end Nonadditivity.SprinkledMask

end

/-! Explicit enlarged-mask secants at finite blocklength. -/
noncomputable section
namespace Nonadditivity.EnlargedContact
open MaskDerivative SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem derivative (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    HasDerivAt (sprinkled f core l)
      (mean (fun b => deriv (mean (fun c => f (joinMask (core b) c))) s) l) s := by
  apply HasDerivAt.fun_sum
  intro b _
  exact (mean_hasDerivAt _ s).differentiableAt.hasDerivAt.const_mul _





end Nonadditivity.EnlargedContact

end

/-! Explicit enlarged-mask secants at finite blocklength. -/

open Nonadditivity
open Nonadditivity.EnlargedContact
open MaskDerivative SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem solution (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    mean (fun b => mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
        f (Function.update (joinMask (core b) c) i true) - f (joinMask (core b) c)) s) l =
      (1-s)*deriv (sprinkled f core l) s := by
  let F (b : Mask) (c : Mask) := f (joinMask (core b) c)
  have each (b : Mask) : mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
      f (Function.update (joinMask (core b) c) i true)-f (joinMask (core b) c)) s =
      (1-s)*deriv (mean (F b)) s := by
    rw [← eligible_slope]
    congr 1
    funext c
    apply Finset.sum_congr rfl
    intro i _
    by_cases hb : core b i=true
    · cases hc : c i <;> simp [F,join_update,joinMask,hb,hc,
        show Function.update (joinMask (core b) c) i true = joinMask (core b) c from
          (show (joinMask (core b) c) i = true by simp [joinMask,hb]) ▸ Function.update_eq_self i _]
    · cases hc : c i <;> simp [F,join_update,joinMask,Bool.eq_false_iff.mpr hb,hc]
  rw [(derivative f core l s).deriv]
  let w (b : Mask) := ∏ i, bit l (b i)
  change (∑ b, w b*mean _ s) = (1-s)*∑ b, w b*deriv (mean (F b)) s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [each b]
  ring
