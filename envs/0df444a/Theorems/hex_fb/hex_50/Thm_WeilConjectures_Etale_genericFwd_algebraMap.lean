-- Prove2me | Theorems.hex_fb.hex_50.Thm_WeilConjectures_Etale_genericFwd_algebraMap
-- name    : WeilConjectures.Etale.genericFwd_algebraMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:08.127145+00:00
-- url     : https://prove2.me/theorems/fb50e303-8e3f-52be-90f6-5a6e6432ef53
-- title:
--   `genericFwd` on $R_1$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. For $r\in R_1$, `genericFwd` sends the image of $r$ to the image of `tensorToBaseChange`$(r)$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_a7.hex_d6.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy2
import Mathlib

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)
local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

theorem WeilConjectures.Etale.genericFwd_algebraMap (r : R₁) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    genericFwd π πB e d w hw (algebraMap R₁ _ r) =
      algebraMap (O₁ ⊗[A₁] B') _ (tensorToBaseChange π πB e d w hw r) := by sorry
