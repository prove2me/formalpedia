-- Prove2me | solution 1 for Nonadditivity.CoreMaskTwirl.physical_chart
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:34.762014+00:00
-- url     : https://prove2.me/submissions/5b921a9e-e245-4a22-a114-6ae7b6052dac

import Definitions.hex_8e.hex_ba.Def_CapacityGap_CoreMaskTwirl
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_8b.hex_b4.Thm_Nonadditivity_CoreTensor_residual_nondegenerate
import Theorems.hex_19.hex_33.Thm_Nonadditivity_DualMask_conditional_eq
import Theorems.hex_b6.hex_6c.Thm_Nonadditivity_WeylEquivalence_equivalent

/-! The physical conditional mask channel in completed-core tensor coordinates. -/
noncomputable section
namespace Nonadditivity.CoreMaskTwirl
open Finset CoreTensor Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (B : LinearMap.BilinForm (ZMod p) V) (S : Submodule (ZMod p) V)
    (U : Submodule (ZMod p) (B.orthogonal S))





variable [Fintype V] [DecidableEq V] {d r s : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

omit [Fintype V] in
theorem residual_weyl (ha : B.IsAlt) (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
    (C : Representation (B.restrict (B.orthogonal S)) s) (z : B.orthogonal (total B S U)) :
    (tensor B ha S hc A C).W z.val = (1:Matrix r r ℂ) ⊗ₖ C.W (annihilator B S U z).val := by
  let e := S.prodEquivOfIsCompl (B.orthogonal S) hc
  have he : e.symm z.val=(0,(annihilator B S U z).val) := by
    apply e.symm_apply_eq.mpr
    change z.val=0+z.val
    simp
  change A.W (e.symm z.val).1 ⊗ₖ C.W (e.symm z.val).2=_
  rw [he,A.zero]

theorem twirl_in_chart (ha : B.IsAlt) (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
    (C : Representation (B.restrict (B.orthogonal S)) s) (X : Representation B d)
    (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ)
    (hg : ∀ v, g (X.W v) = (tensor B ha S hc A C).W v) (b : Matrix d d ℂ) :
    g ((Fintype.card (B.orthogonal (total B S U)):ℂ)⁻¹ • ∑ z : B.orthogonal (total B S U),
        X.W z.val * b * (X.W z.val)ᴴ) = ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b) := by
  let e := annihilator B S U
  have hg' (z : B.orthogonal (total B S U)) :
      g (X.W z.val)=(1:Matrix r r ℂ) ⊗ₖ C.W (e z).val :=
    (hg z.val).trans (residual_weyl B S U ha hc A C z)
  rw [map_smul,map_sum,Fintype.card_congr e.toEquiv]
  unfold ResidualTwirl.twirl
  congr 1
  have adj (a : Matrix d d ℂ) : g aᴴ = (g a)ᴴ := map_star g a
  simp only [map_mul,adj,hg']
  exact e.toEquiv.sum_comp (fun u => ((1:Matrix r r ℂ) ⊗ₖ C.W u.val) * g b * ((1:Matrix r r ℂ) ⊗ₖ C.W u.val)ᴴ)



end Nonadditivity.CoreMaskTwirl

end

/-! The physical conditional mask channel in completed-core tensor coordinates. -/

open Nonadditivity
open Nonadditivity.CoreMaskTwirl
open Finset CoreTensor Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (B : LinearMap.BilinForm (ZMod p) V) (S : Submodule (ZMod p) V)
    (U : Submodule (ZMod p) (B.orthogonal S))





variable [Fintype V] [DecidableEq V] {d r s : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

theorem solution {m : ℕ} [Nonempty d] (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (S : Submodule (ZMod p) (Fin m → ZMod p))
    (hcore : CoreCompletion.radical B S=⊥) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ v, g (X.W v) = (tensor B ha S hc A C).W v) ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=total B S U → ∀ b : Matrix d d ℂ,
        g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
          ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) := by
  obtain ⟨hc,hS,hR⟩ := residual_nondegenerate B ha hn S hcore
  obtain ⟨r,hr,W,hz,hm,had,ht⟩ := PhysicalWeyl.exists_representation (B.restrict S) (fun x => ha x.val) hS h₂
  obtain ⟨s,hs,Z,hz',hm',had',ht'⟩ := PhysicalWeyl.exists_representation (B.restrict _) (fun x => ha x.val) hR h₂
  let A : Representation (B.restrict S) r := ⟨W,hz,hm,had,ht⟩
  let C : Representation (B.restrict (B.orthogonal S)) s := ⟨Z,hz',hm',had',ht'⟩
  have cr : Fintype.card S=Fintype.card r*Fintype.card r := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=S),Module.card_eq_pow_finrank (K:=ZMod p) (V:=r),←pow_add,hr]
  have cs : Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=B.orthogonal S),Module.card_eq_pow_finrank (K:=ZMod p) (V:=s),←pow_add,hs]
  have hsize : Fintype.card (Fin m → ZMod p)=Fintype.card (r×s)*Fintype.card (r×s) := by
    rw [←Fintype.card_congr (S.prodEquivOfIsCompl (B.orthogonal S) hc).toEquiv,Fintype.card_prod,cr,cs,Fintype.card_prod]
    ring
  let Y := tensor B ha S hc A C
  obtain ⟨g,hg⟩ := WeylEquivalence.equivalent B ha X.W Y.W X.zero Y.zero X.mul Y.mul X.adjoint Y.adjoint
    X.trace Y.trace hd hsize
  refine ⟨r,s,hc,A,C,g,cr,cs,hg,?_⟩
  intro mask U hU b
  rw [DualMask.conditional_eq,hU]
  exact twirl_in_chart B S U ha hc A C X g hg b
