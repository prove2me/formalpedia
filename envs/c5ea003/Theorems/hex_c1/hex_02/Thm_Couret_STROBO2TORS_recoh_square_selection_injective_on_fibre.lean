-- Prove2me | Theorems.hex_c1.hex_02.Thm_Couret_STROBO2TORS_recoh_square_selection_injective_on_fibre
-- name    : Couret.STROBO2TORS.recoh_square_selection_injective_on_fibre
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:42:49.510122+00:00
-- url     : https://prove2.me/theorems/c10230de-98e4-41ba-bc6a-ef0e9304bc40
-- title:
--   A globally reconstructing square-selected bank separates each fibre
-- statement:
--   Let $G$ be an abelian group, $H=G[2]$, $K=G[3]$, and $P_\chi(S)=\sum_{x\in S}\chi(x)$ for a complex additive character $\chi$ (so $\chi(x+y)=\chi(x)\chi(y)$). Write $Q_S$ for ordered-sum counts and $\mathcal O_B(S)=(Q_S,(P_{\chi_i}(S))_i)$ for a bank $B=(\chi_i)$. Let a selection rule assign a bank of $k$ characters to every function $G\to\mathbb N$. If the combined square and selected-bank observation is injective on all three-element supports, then for every finite support $S$ the bank selected by $Q_S$ has injective readings on $$F(S).$$ No cardinality premise is imposed on this reference support $S$.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/RecohFibreOptimal.lean, lines 197–217; source file SHA-256 609b61fbff59a0b55eb1cdb79538dc43bc1d0ed28d4633216dc67d9b09fe3bac; theorem Couret.STROBO2TORS.recoh_square_selection_injective_on_fibre

import Aesop
import Definitions.hex_c7.hex_2c.Def_Couret_RecohFibreOptimal_b9d6825ce497
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Definitions.hex_38.hex_94.Def_Couret_RecohReconstruction_b9109c17baa8
import Definitions.hex_a0.hex_23.Def_Couret_RecohPrimaryCharacters_3b850762e03a
import Definitions.hex_eb.hex_c4.Def_Couret_RecohOptimalBank_e8b60aaa0883
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-!
Optimal character banks selected from the observed labelled ordered square.
The selected bank is fixed on its entire fibre. Selection is existential;
this module does not implement selection from raw or typed decoder input.
-/

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem recoh_square_selection_injective_on_fibre {k : ℕ}
    (select : (G → ℕ) → (Fin k → AddChar G ℂ))
    (hinj : Function.Injective (fun S : {S : Finset G // S.card = 3} =>
      recohSquareSelectedObservation select S.1)) (S : Finset G) :
    Set.InjOn (fun T : Finset G => fun i =>
      recohSupportProbe (select (orderedSquare S) i) T) (squareFibre S) := by sorry












end Couret.STROBO2TORS
