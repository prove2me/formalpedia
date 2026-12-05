-- Prove2me | Theorems.hex_f7.hex_b8.Thm_WeilConjectures_Etale_etaleChartData_fibre
-- name    : WeilConjectures.Etale.etaleChartData_fibre
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:05.120073+00:00
-- url     : https://prove2.me/theorems/f7b8804e-642a-54a5-93d3-c049ba7f1eae
-- title:
--   Base change data for the square (2.9.3) along a $K$-point
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $e\in\mathbb N$, $\psi:A\to A'$ a map of finitely generated $K$-algebras with $u=\operatorname{Spec}\psi$ étale, $u':\mathbb A^e_{A'}\to\mathbb A^e_A$ its base change, $m'$, $m$ finite locally projective models of $u'$, $u$, $C$ a model of $\mathbb A^e_A\to\operatorname{Spec}A$ and $C'$ its pullback along $u$ (cartesian squares), and $c$ a model of the composite $f:\mathbb A^e_{A'}\to\operatorname{Spec}A$, all locally projective, and $\varphi:A\to K$ a $K$-point. There are $B'=K\otimes_AA'$ (finitely generated and étale over $K$), maps $\varphi':A'\to B'$, $\psi_B:K\to B'$, base-changed charts $u_B$, $u'_B$ and models $m'_B$, $C_B$, $m_B$, $C'_B$, $c_B$ (finite, locally projective, flat and quasi-finite as needed) related to the original ones by cartesian squares.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.44.9 (tag 02V6, base change of a locally projective morphism), p. 103; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.26.8 (tag 01U9), p. 47. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.etaleChartData_fibre {K : Type} [Field K] [IsAlgClosed K]
    {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (ψ : A →ₐ[K] A') (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = u)
    (hue : Etale u) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (u' : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of (MvPolynomial (Fin e) A)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψ.toRingHom)) = u')
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    (m' : Model u') [IsFinite m'.p]
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A)))))
    (hC : LocallyProjective K C.p)
    (m : Model u) [IsFinite m.p]
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {vPC : C'.P ⟶ C.P} (hJC : IsPullback u' C'.j C.j vPC) (hPC : IsPullback vPC C'.p C.p u)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A))) = f)
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) (φ : A →ₐ[K] K) :
    ∃ (B' : Type) (_ : CommRing B') (_ : Algebra K B') (_ : Algebra.FiniteType K B')
      (φ' : A' →ₐ[K] B') (ψB : K →ₐ[K] B') (uB : Spec (.of B') ⟶ Spec (.of K))
      (u'B : Spec (.of (MvPolynomial (Fin e) B')) ⟶ Spec (.of (MvPolynomial (Fin e) K)))
      (m'B : Model u'B) (CB : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
      (mB : Model uB) (C'B : Model (Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B')))))
      (fB : Spec (.of (MvPolynomial (Fin e) B')) ⟶ Spec (.of K)) (cB : Model fB)
      (vPCB : C'B.P ⟶ CB.P) (vPa : m'B.P ⟶ m'.P) (vPC0 : CB.P ⟶ C.P) (vQ : mB.P ⟶ m.P)
      (vPC' : C'B.P ⟶ C'.P) (vPc : cB.P ⟶ c.P),
      Spec.map (CommRingCat.ofHom ψB.toRingHom) = uB ∧ Etale uB ∧ Flat uB ∧
      LocallyOfFinitePresentation uB ∧ LocallyQuasiFinite uB ∧
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψB.toRingHom)) = u'B ∧ Flat u'B ∧
      LocallyOfFinitePresentation u'B ∧ LocallyQuasiFinite u'B ∧
      TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) B'))) ∧
      IsFinite m'B.p ∧ LocallyProjective K m'B.p ∧ LocallyProjective K CB.p ∧ IsFinite mB.p ∧
      LocallyProjective K mB.p ∧ LocallyProjective K C'B.p ∧ LocallyProjective K cB.p ∧
      IsPullback u'B C'B.j CB.j vPCB ∧ IsPullback vPCB C'B.p CB.p uB ∧
      u'B ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) = fB ∧
      Spec.map (CommRingCat.ofHom (algebraMap B' (MvPolynomial (Fin e) B'))) ≫ uB = fB ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))) m'B.j m'.j vPa ∧
      IsPullback vPa m'B.p m'.p (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ.toRingHom))) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ.toRingHom))) CB.j C.j vPC0 ∧
      IsPullback vPC0 CB.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom φ'.toRingHom)) mB.j m.j vQ ∧
      IsPullback vQ mB.p m.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))) C'B.j C'.j vPC' ∧
      IsPullback vPC' C'B.p C'.p (Spec.map (CommRingCat.ofHom φ'.toRingHom)) ∧
      IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) φ'.toRingHom))) cB.j c.j vPc ∧
      IsPullback vPc cB.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by sorry
