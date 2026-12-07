-- Prove2me | Definitions.hex_af.hex_8b.Def_CatalogueBridge
-- name    : CatalogueBridge
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:43.173654+00:00
-- url     : https://prove2.me/theorems/af8b9809-403a-5515-a267-47b2f2b3332e
-- title:
--   Catalogue Bridge (CatalogueBridge)
-- statement:
--   Catalogue Bridge in the catalogue channel construction.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/tree/7e14d9a8d2f86991f0e60b56933a0c045f4c62ba/lean (Prove2Me coordinate transport, CatalogueBridge.lean).

import Definitions.hex_f5.hex_47.Def_CapacityGap_DeterministicCatalogueLayout
import Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

namespace Nonadditivity.CatalogueBridge











namespace S
open private unpack rowDigits from Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
abbrev unrank := @unpack
abbrev row := @rowDigits
end S
namespace D
abbrev unrank := @Nonadditivity.DeterministicCatalogue.unpack
abbrev row := @Nonadditivity.DeterministicCatalogue.rowDigits
end D

variable (p : ℕ) [Fact p.Prime]
theorem matrixAt_eq : ∀ (h : ℕ) (i : Fin (CatalogueSubmission.count p h))
    (j : Fin (DeterministicCatalogue.count p h)), i.val = j.val →
    CatalogueSubmission.matrixAt p h i = (DeterministicCatalogue.catalogue p h j).val := by
  intro h
  induction h with
  | zero => intros; rfl
  | succ h ih =>
    intro i j hij
    let a := S.unrank p h i
    let b := D.unrank p h j
    have h₁ : a.1 = b.1 := Fin.ext (congrArg (fun x => x % (p^(2*h+1)-1)) hij)
    have h₂ : a.2.1 = b.2.1 := Fin.ext (congrArg (fun x => x / (p^(2*h+1)-1) % p^(2*h)) hij)
    have h₃ : a.2.2.val = b.2.2.val := congrArg (fun x => x / (p^(2*h+1)-1) / p^(2*h)) hij
    change CatalogueSubmission.join (S.row p (2*h) a.1).val _ (CatalogueSubmission.digits p (2*h) a.2.1)
      (CatalogueSubmission.matrixAt p h a.2.2) = _
    have step := ih a.2.2 b.2.2 h₃
    rw [step]
    change CatalogueSubmission.join (S.row p (2*h) a.1).val (CatalogueSubmission.firstPivot (S.row p (2*h) a.1))
      (CatalogueSubmission.digits p (2*h) a.2.1) _ =
      DeterministicCatalogue.join (D.row p (2*h) b.1).val (DeterministicCatalogue.firstPivot (D.row p (2*h) b.1))
      (DeterministicCatalogue.digits p (2*h) b.2.1) _
    rw [h₁,h₂]
    rfl

 def assemble (m h c q f : ℕ) (hm : q*c*(2*h)+f*2=m)
    (table : Fin c → Matrix (Fin (2*h)) (Fin (2*h)) (ZMod p)) :
    Matrix (Fin m) (Fin m) (ZMod p) :=
  let e : (Fin (2*h) × (Fin q × Fin c)) ⊕ (Fin 2 × Fin f) ≃ Fin (q*c*(2*h)+f*2) :=
    ((Equiv.sumCongr ((Equiv.prodComm _ _).trans ((Equiv.prodCongr finProdFinEquiv
      (Equiv.refl _)).trans finProdFinEquiv))
      ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv)
  let s := (e.trans (finCongr hm)).symm
  let M := Matrix.fromBlocks (Matrix.blockDiagonal fun i : Fin q × Fin c => table i.2)
      0 0 (Matrix.blockDiagonal fun _ : Fin f => (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) (ZMod p)))
  M.submatrix s s








end Nonadditivity.CatalogueBridge


