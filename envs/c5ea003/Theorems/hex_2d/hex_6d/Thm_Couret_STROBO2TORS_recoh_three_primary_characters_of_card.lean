-- Prove2me | Theorems.hex_2d.hex_6d.Thm_Couret_STROBO2TORS_recoh_three_primary_characters_of_card
-- name    : Couret.STROBO2TORS.recoh_three_primary_characters_of_card
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T19:56:32.005436+00:00
-- url     : https://prove2.me/theorems/2d6d2763-35ae-4660-92a1-51398db3ecf1
-- title:
--   Three-primary characters separate three-torsion
-- statement:
--   Let $G$ be an abelian group, $H=G[2]$, $K=G[3]$, and $P_\chi(S)=\sum_{x\in S}\chi(x)$ for a complex additive character $\chi$ (so $\chi(x+y)=\chi(x)\chi(y)$). Write $Q_S$ for ordered-sum counts and $\mathcal O_B(S)=(Q_S,(P_{\chi_i}(S))_i)$ for a bank $B=(\chi_i)$. Assume $G$ finite with $|K|=3^s$. There exist $s$ characters $\chi_i$ such that every value has three-power order, every $\chi_i$ is trivial on $H$, and $$x\in K,\quad\chi_i(x)=1\ (i<s)\Longrightarrow x=0.$$
--
--   The three-power exponent may depend on both index and group element.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/RecohPrimaryCharacters.lean, lines 196–214; source file SHA-256 aac0eb1afaa745a9c06971d4d58da34eac3567a8d188e887ea7a48d1d5932cfb; theorem Couret.STROBO2TORS.recoh_three_primary_characters_of_card

import Definitions.hex_a0.hex_23.Def_Couret_RecohPrimaryCharacters_3b850762e03a
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Theorems.hex_d9.hex_d3.Thm_Couret_STROBO2TORS_recoh_primary_characters_of_subgroup_card
import Theorems.hex_70.hex_ae.Thm_Couret_STROBO2TORS_recoh_torsion_subgroup_nsmul
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality

set_option autoImplicit false

/-!
Primary complex character banks for finite abelian groups.

The construction takes coordinates on the subgroup killed by a prime p,
extends their standard complex characters to G, then raises each extension
to the factor of |G| coprime to p.  This gives p-primary characters without
assuming that G itself has exponent p.  All existence statements below are
proved from group structure and cardinality; separation is a conclusion.
-/

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G]









variable [Fintype G]

theorem recoh_three_primary_characters_of_card
    (s : ℕ)
    (hcard : Nat.card (recohTorsionSubgroup (G := G) 3) = 3 ^ s) :
    ∃ bank : Fin s → AddChar G ℂ,
      (∀ i x, ∃ n : ℕ, (bank i x) ^ (3 ^ n) = 1) ∧
      (∀ i x, x + x = 0 → bank i x = 1) ∧
      (∀ x : G, (x + x) + x = 0 → (∀ i, bank i x = 1) → x = 0) := by sorry


end Couret.STROBO2TORS
