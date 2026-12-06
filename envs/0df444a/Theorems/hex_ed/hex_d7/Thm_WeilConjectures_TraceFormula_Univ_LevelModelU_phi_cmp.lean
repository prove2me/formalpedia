-- Prove2me | Theorems.hex_ed.hex_d7.Thm_WeilConjectures_TraceFormula_Univ_LevelModelU_phi_cmp
-- name    : WeilConjectures.TraceFormula.Univ.LevelModelU.phi_cmp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:42:34.308294+00:00
-- url     : https://prove2.me/theorems/edd73498-86b6-5e2b-b1eb-813dc7a09fb2
-- title:
--   The Frobenius endomorphisms of two level models agree up to homotopy under comparison
-- statement:
--   In the situation of the comparison of free models of levels $\nu+1$ and $\nu$, let $F$ and $F_1$ be endomorphisms of $L$ and $L_1$ compatible with $\rho$ up to homotopy, represented on the models by matrix endomorphisms $\varphi$ and $\varphi_1$ up to homotopy. Then, under the comparison homotopy equivalence $K$, the reduction of $\varphi_1$ and $\varphi$ agree up to homotopy: $K\circ\overline{\varphi_1}\simeq\varphi\circ K$.
-- source:
--   SGA 4½, Rapport sur la formule des traces, 4.11 (bounded complexes of finite free ℤ/ℓ^{ν+1}-modules). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Matrix
open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal
universe u w

theorem WeilConjectures.TraceFormula.Univ.LevelModelU.phi_cmp {ℓ : ℕ} {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ} {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))} (P : LevelModelU L N) (P₁ : LevelModelU L₁ N)
    {ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i} (hρ : Cx.IsChain L₁ L ρ)
    {F : ∀ i, L.X i →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i} (hF : Cx.IsChain L L F)
    {F₁ : ∀ i, L₁.X i →ₗ[ZMod (ℓ ^ (ν + 1 + 1))] L₁.X i}
    (hρF : Cx.Htp L₁ L (fun i ↦ (ρ i).comp (F₁ i)) fun i ↦ (F i).comp (ρ i))
    {φ : ∀ i, Matrix (Fin (P.r i)) (Fin (P.r i)) (ZMod (ℓ ^ (ν + 1)))} (hφ : P.C.IsEndo φ)
    (hφu : Cx.Htp P.C.toCx L (fun i ↦ (P.u i).comp (lin (C := P.C) (D := P.C) φ i))
      fun i ↦ (F i).comp (P.u i))
    {φ₁ : ∀ i, Matrix (Fin (P₁.r i)) (Fin (P₁.r i)) (ZMod (ℓ ^ (ν + 1 + 1)))}
    (hφ₁ : P₁.C.IsEndo φ₁)
    (hφu₁ : Cx.Htp P₁.C.toCx L₁ (fun i ↦ (P₁.u i).comp (lin (C := P₁.C) (D := P₁.C) φ₁ i))
      fun i ↦ (F₁ i).comp (P₁.u i))
    (K : HEquiv (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C)
    (hK : Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
      (fun i ↦ (P.u i).comp (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C) K.f i))
      (P₁.ut ρ)) :
    Htpic (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C
      (fun i ↦ K.f i * (φ₁ i).map (redZ (ℓ := ℓ) ν)) fun i ↦ φ i * K.f i := by sorry
