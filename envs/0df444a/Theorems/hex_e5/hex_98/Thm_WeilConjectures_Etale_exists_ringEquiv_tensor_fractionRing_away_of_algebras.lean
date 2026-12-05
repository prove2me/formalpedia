-- Prove2me | Theorems.hex_e5.hex_98.Thm_WeilConjectures_Etale_exists_ringEquiv_tensor_fractionRing_away_of_algebras
-- name    : WeilConjectures.Etale.exists_ringEquiv_tensor_fractionRing_away_of_algebras
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:37.003185+00:00
-- url     : https://prove2.me/theorems/e598e41a-7300-52dc-b2e8-e5b326d04372
-- title:
--   $O_1\otimes_AL\cong S[1/\pi]$, with $S[1/\pi]$ named
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $S=O_1\otimes_{A_1}B'$. Let $B$ be a discrete valuation ring with uniformizer $\pi_B$ and fraction field $L$, $e,d>0$. There is a ring isomorphism $O_1\otimes_AL\cong S[1/\pi]$ (`genericFibreRing`) sending $o\otimes1$ to $o\otimes1$ (`genericFibreLeft`) and $1\otimes b$ ($b\in B$) to $1\otimes b$ (`genericFibreRight`).
--
--   **Formalization Note.** This is the same assertion as `exists_ringEquiv_tensor_fractionRing_away`, with the target ring $S[1/\pi]$ and its two structure maps given by named definitions instead of local algebra structures in the statement.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_63.hex_b9.Def_WeilConjectures_Etale_GenericFibreRing

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct

theorem WeilConjectures.Etale.exists_ringEquiv_tensor_fractionRing_away_of_algebras
    {A B L : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L]
    [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
    (π : A) (πB : B) (hirr : Irreducible πB) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e) :
    ∃ ι : (AdjoinRoot (X ^ (e * d) - C π) ⊗[A] L) ≃+* genericFibreRing π πB e d w hw,
      (∀ o : AdjoinRoot (X ^ (e * d) - C π), ι (o ⊗ₜ 1) = genericFibreLeft π πB e d w hw o) ∧
      (∀ b : B, ι ((1 : AdjoinRoot (X ^ (e * d) - C π)) ⊗ₜ algebraMap B L b) =
        genericFibreRight π πB e d w hw b) := by sorry
