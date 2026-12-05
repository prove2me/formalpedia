-- Prove2me | Definitions.hex_fe.hex_20.Def_CapacityGap_PhysicalWeyl
-- name    : CapacityGap_PhysicalWeyl
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:32.359217+00:00
-- url     : https://prove2.me/theorems/fe20412c-f368-5c00-a495-784331055bd0
-- title:
--   Half-dimensional Weyl representations via a maximal isotropic subspace
-- statement:
--   Half-dimensional Weyl representations via a maximal isotropic subspace.
--
--   The subspace equals its orthogonal complement. In a nondegenerate alternating form its dimension is exactly half the ambient dimension. Exponent for the phase on the basis vector x, with the first argument in the isotropic subspace and the second in an arbitrary complement. The multiplier for two successive shifts.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/PhysicalWeyl.lean

import Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Half-dimensional Weyl representations via a maximal isotropic subspace. -/
noncomputable section
namespace Nonadditivity.PhysicalWeyl

open Finset Submodule
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The subspace equals its orthogonal complement. In a nondegenerate
alternating form its dimension is exactly half the ambient dimension. -/
theorem lagrangian [Finite V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) :
    ∃ L R : Submodule K V, L = B.orthogonal L ∧ IsCompl L R ∧
      Module.finrank K R + Module.finrank K R = Module.finrank K V := by
  classical
  letI : Finite (Submodule K V) := Finite.of_injective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
  letI := Fintype.ofFinite (Submodule K V)
  let iso := univ.filter fun W : Submodule K V => W ≤ B.orthogonal W
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image iso (fun W => Module.finrank K W)
    (show iso.Nonempty from ⟨⊥, mem_filter.mpr ⟨mem_univ _,bot_le⟩⟩)
  have hi := (mem_filter.mp hL).2
  have eq : L = B.orthogonal L := le_antisymm hi (by
    intro x hx
    by_contra hnot
    let T := L ⊔ K ∙ x
    have hlt : L < T := lt_of_le_of_ne le_sup_left (fun h => hnot
      (h.symm ▸ ((le_sup_right : K ∙ x ≤ T) (mem_span_singleton_self x))))
    have hnew : T ≤ B.orthogonal T := by
      intro v hv w hw
      obtain ⟨l,hl,u,hu,rfl⟩ := mem_sup.mp hv
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hu
      obtain ⟨l',hl',u',hu',rfl⟩ := mem_sup.mp hw
      obtain ⟨b,rfl⟩ := mem_span_singleton.mp hu'
      have hll : B l' l = 0 := hi hl l' hl'
      have hxl : B x l = 0 := ha.isRefl l x (hx l hl)
      have hlx : B l' x = 0 := hx l' hl'
      change B (l'+b • x) (l+a • x) = 0
      simp [hll,hxl,hlx,ha x]
    exact (not_lt_of_ge (hmax T (mem_filter.mpr ⟨mem_univ _,hnew⟩))) (finrank_lt_finrank_of_lt hlt))
  obtain ⟨R,hR⟩ := L.exists_isCompl
  refine ⟨L,R,eq,hR,?_⟩
  have d := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) L
  have hker : LinearMap.ker B = ⊥ := LinearMap.ker_eq_bot'.mpr (fun x hx => hn.1 x (by simp [hx]))
  rw [←eq,hker,inf_bot_eq,finrank_bot,add_zero] at d
  have d' := Submodule.finrank_add_eq_of_isCompl hR
  omega

variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod p) E]

/-- Exponent for the phase on the basis vector x, with the first argument
in the isotropic subspace and the second in an arbitrary complement. -/
def phase (B : LinearMap.BilinForm (ZMod p) E) {L R : Submodule (ZMod p) E}
    (v : L × R) (x : R) : ZMod p :=
  B v.1.val x.val + B v.2.val x.val/2 + B v.1.val v.2.val/2

/-- The multiplier for two successive shifts. -/
theorem phase_add (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    {L R : Submodule (ZMod p) E} (hi : L ≤ B.orthogonal L) (v w : L × R) (x : R) :
    phase B w x + phase B v (w.2+x) =
      B (v.1.val+v.2.val) (w.1.val+w.2.val)/2 + phase B (v+w) x := by
  have hll : B v.1.val w.1.val=0 := hi w.1.property _ v.1.property
  have hrl : B v.2.val w.1.val = -B w.1.val v.2.val := (ha.neg_eq _ _).symm
  simp [phase,map_add, hll,hrl]
  field_simp
  ring

/-- The shift-and-phase matrix on the full complement. -/
def matrix (B : LinearMap.BilinForm (ZMod p) E) {L R : Submodule (ZMod p) E}
    (v : L × R) : Matrix R R ℂ :=
  fun a b => if a = v.2+b then ZMod.stdAddChar (phase B v b) else 0

theorem zero (B : LinearMap.BilinForm (ZMod p) E) (L R : Submodule (ZMod p) E) :
    matrix B (0 : L×R) = 1 := by
  ext a b
  simp [matrix,phase,Matrix.one_apply]

theorem mul (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    {L R : Submodule (ZMod p) E} [Fintype R] (hi : L ≤ B.orthogonal L) (v w : L × R) :
    matrix B v * matrix B w = ZMod.stdAddChar (B (v.1.val+v.2.val) (w.1.val+w.2.val)/2) • matrix B (v+w) := by
  ext a b
  rw [Matrix.mul_apply,sum_eq_single (w.2+b)]
  · simp only [matrix,Matrix.smul_apply,smul_eq_mul,Prod.snd_add,add_assoc]
    split_ifs
    · rw [mul_comm,← AddChar.map_add_eq_mul,phase_add B ha h₂ hi,AddChar.map_add_eq_mul]
    · simp
  · intro j _ hj
    simp [matrix,hj]
  · simp

theorem adjoint (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    {L R : Submodule (ZMod p) E} (v : L × R) :
    (matrix B v)ᴴ = matrix B (-v) := by
  ext a b
  change star (if b = v.2 + a then _ else _) = _
  by_cases h : b = v.2+a
  · subst b
    have hneg : phase B (-v) (v.2+a) = -phase B v a := by
      simp [phase,map_add,ha v.2.val]
      field_simp
      ring
    simp only [matrix,Prod.snd_neg,neg_add_cancel_left,hneg]
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  · have h' : a ≠ -v.2+b := by
      intro he
      apply h
      rw [he,add_neg_cancel_left]
    simp [matrix,h,h']

theorem trace (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate)
    {L R : Submodule (ZMod p) E} [Fintype R] (hi : L ≤ B.orthogonal L) (hc : IsCompl L R)
    (v : L × R) : (matrix B v).trace = if v=0 then (Fintype.card R : ℂ) else 0 := by
  classical
  by_cases hv : v=0
  · simp [hv,zero]
  rw [if_neg hv]
  by_cases hr : v.2=0
  · let ψ : AddChar R ℂ := ZMod.stdAddChar.compAddMonoidHom ((B v.1.val).comp R.subtype).toAddMonoidHom
    have hψ : ψ ≠ 0 := by
      intro he
      have hR (r : R) : B v.1.val r.val=0 := by
        apply ZMod.injective_stdAddChar
        change ψ r = _
        simp [he]
      have hL := hn.1 v.1.val (fun x => by
        obtain ⟨l,hl,r,hr',rfl⟩ : ∃ l ∈ L, ∃ r ∈ R, l+r=x := by
          rw [← Submodule.mem_sup,hc.sup_eq_top]; exact Submodule.mem_top
        have hh : B v.1.val l=0 := hi hl _ v.1.property
        simpa [hh] using hR ⟨r,hr'⟩)
      exact hv (Prod.ext (Subtype.ext hL) hr)
    convert AddChar.sum_eq_zero_iff_ne_zero.mpr hψ using 1
    apply sum_congr rfl
    intro i _
    simp [Matrix.diag,matrix,phase,hr,ψ]
  · have ne (i : R) : i ≠ v.2+i := by
      intro he
      exact hr (add_right_cancel (b:=i) (show v.2+i=0+i by simpa using he.symm))
    simp [Matrix.trace,Matrix.diag,matrix,ne]

/-- A nondegenerate alternating form on one displacement space has a
Weyl realization on a register with exactly half its coordinate dimension.
The same realization supplies all tensor powers. -/
theorem exists_representation [Fintype E] [DecidableEq E] [FiniteDimensional (ZMod p) E]
    (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) :
    ∃ R : Submodule (ZMod p) E, Module.finrank (ZMod p) R + Module.finrank (ZMod p) R =
      Module.finrank (ZMod p) E ∧ ∃ W : E → Matrix R R ℂ, W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w)) ∧
      (∀ v, W (-v)=(W v)ᴴ) ∧
      (∀ v, (W v).trace = if v=0 then (Fintype.card R : ℂ) else 0) := by
  classical
  obtain ⟨L,R,heq,hc,dim⟩ := lagrangian B ha hn
  let e := (Submodule.prodEquivOfIsCompl L R hc).symm
  have split (v : E) : (e v).1.val+(e v).2.val=v := (Submodule.prodEquivOfIsCompl L R hc).apply_symm_apply v
  refine ⟨R,dim,fun v => matrix B (e v),?_,?_,?_,?_⟩
  · change matrix B (e 0) = 1
    rw [map_zero,zero]
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  · intro v w
    simpa only [map_add,split] using mul B ha h₂ heq.le (e v) (e w)
  · intro v
    change matrix B (e (-v)) = (matrix B (e v))ᴴ
    rw [map_neg,adjoint B ha h₂]
  · intro v
    simpa using trace B hn heq.le hc (e v)

/-- The split-basis representation used in the physical matrix algebra has
the same alternating phase used by the expectation and radial bounds. -/
theorem alternating_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : RandomForm.UpperPairs ι → K) (v w : ι → K) :
    (ChartCore.matrix J).toBilin' v w = RandomForm.alternating J v w := by
  classical
  let A (i j : ι) := if h : i < j then J ⟨(i,j),h⟩ else 0
  have hA (i j : ι) : ChartCore.matrix J i j = A i j - A j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [ChartCore.matrix,A,h,h.not_gt]
    · simp [ChartCore.matrix,A,h]
    · simp [ChartCore.matrix,A,h,h.not_gt]
  have swap : (∑ i, ∑ j, v i * A j i * w j) = ∑ i, ∑ j, v j * A i j * w i := Finset.sum_comm
  rw [Matrix.toBilin'_apply]
  simp_rw [hA,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [swap,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Fintype.sum_prod_type']
  exact Finset.sum_congr_set {e : ι × ι | e.1 < e.2}
    (fun e => v e.1 * A e.1 e.2 * w e.2 - v e.2 * A e.1 e.2 * w e.1)
    (fun e => J e * (v e.val.1*w e.val.2-v e.val.2*w e.val.1))
    (by rintro ⟨i,j⟩ h; change i < j at h; dsimp [A]; rw [dif_pos h]; ring)
    (by rintro ⟨i,j⟩ h; change ¬i < j at h; simp [A,h])

/-- The actual independent upper-triangular form has a physical Weyl
representation of dimension p^(m/2) with the prescribed operations. -/
theorem exists_for_form {m : ℕ} (J : RandomForm.UpperPairs (Fin m) → ZMod p)
    (h₂ : (2:ZMod p)≠0) (hn : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) :
    ∃ R : Submodule (ZMod p) (Fin m → ZMod p), Fintype.card R = p^(m/2) ∧
      ∃ W : (Fin m → ZMod p) → Matrix R R ℂ, W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar (RandomForm.alternating J v w / 2) • W (v+w)) ∧
      (∀ v, W (-v)=(W v)ᴴ) ∧
      (∀ v, (W v).trace = if v=0 then (Fintype.card R : ℂ) else 0) := by
  classical
  have ha := ChartCore.matrix_isAlt J h₂
  have hn' : (ChartCore.matrix J).toBilin'.SeparatingLeft := by
    intro v h
    exact LinearMap.ker_eq_bot'.mp hn v (LinearMap.ext h)
  obtain ⟨R,hR,W,hz,hm,hadj,htr⟩ := exists_representation _ ha
    (ha.isRefl.nondegenerate_iff_separatingLeft.mpr hn') h₂
  simp only [Module.finrank_pi,Fintype.card_fin] at hR
  refine ⟨R,?_,W,hz,?_,hadj,htr⟩
  · rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]
    congr 1
    omega
  · simpa only [alternating_eq] using hm

end Nonadditivity.PhysicalWeyl


