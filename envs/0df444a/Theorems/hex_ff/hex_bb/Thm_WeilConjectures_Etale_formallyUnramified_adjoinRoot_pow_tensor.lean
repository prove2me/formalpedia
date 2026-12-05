-- Prove2me | Theorems.hex_ff.hex_bb.Thm_WeilConjectures_Etale_formallyUnramified_adjoinRoot_pow_tensor
-- name    : WeilConjectures.Etale.formallyUnramified_adjoinRoot_pow_tensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:29.733747+00:00
-- url     : https://prove2.me/theorems/ffbb67eb-f3f6-5bb1-a0f6-3d19c18fcced
-- title:
--   $S$ is formally unramified over $O_1$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Let $A\to B$ be a local map of local rings, $B$ essentially of finite type over $A$ with maximal ideal $(\pi_B)$, $e$ invertible in $B$, and the residue field extension separable. Then $S$ is formally unramified over $O_1$ for every $d$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing Polynomial TensorProduct

theorem WeilConjectures.Etale.formallyUnramified_adjoinRoot_pow_tensor
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Algebra.EssFiniteType A B]
    (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (e : ℕ) (he : IsUnit (e : B)) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField)
    (d : ℕ) :
    let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    let _ := (adjoinRootPowMap π e d).toAlgebra
    Algebra.FormallyUnramified (AdjoinRoot (X ^ (e * d) - C π))
      (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
        AdjoinRoot (X ^ e - C (w : B))) := by sorry
