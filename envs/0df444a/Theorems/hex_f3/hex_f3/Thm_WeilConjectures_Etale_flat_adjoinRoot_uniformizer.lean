-- Prove2me | Theorems.hex_f3.hex_f3.Thm_WeilConjectures_Etale_flat_adjoinRoot_uniformizer
-- name    : WeilConjectures.Etale.flat_adjoinRoot_uniformizer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:44:02.897692+00:00
-- url     : https://prove2.me/theorems/f3f32d16-2eec-58f5-b072-371e23b76438
-- title:
--   $B'$ is flat over $A_1$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Let $A$ be a discrete valuation ring with uniformizer $\pi$, $B$ a domain over $A$ with $\pi_B\neq0$ and $e>0$. Then $B'$ is flat over $A_1$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 22.10 (tag 0539), p. 53. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C
import Mathlib
import Definitions.hex_59.hex_a9.Def_WeilConjectures_Etale_IsUnramifiedAtAdjoinRootUniformizerDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.flat_adjoinRoot_uniformizer {A B : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [Algebra A B]
    (π : A) (hπ : Irreducible π) (πB : B) (hπB0 : πB ≠ 0) (e : ℕ) (he : 0 < e) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
    let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Module.Flat (AdjoinRoot (X ^ e - C π)) (AdjoinRoot (X ^ e - C (w : B))) := by sorry
