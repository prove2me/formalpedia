-- Prove2me | Theorems.hex_a4.hex_5b.Thm_Couret_STROBO2TORS_ordinaryFibre_inter_twoTorsion_card_constant
-- name    : Couret.STROBO2TORS.ordinaryFibre_inter_twoTorsion_card_constant
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:05:20.475875+00:00
-- url     : https://prove2.me/theorems/a45b22b5-2a02-455f-b13d-9b5883c3ccff
-- title:
--   The two-torsion profile is constant on an ordinary fibre
-- statement:
--   Let $G$ be a finite abelian group, $N=|G|$, $H=G[2]=\{u:2u=0\}$, $h=|H|$, $t=|G[3]|$, and $D=|2G|$. Write $R_S(z)$ for the ordered pair-sum count of a finite support $S$, $F(S)=\{T:|T|=3,R_T=R_S\}$, $O(S)=\{S+u:u\in H\}$, and $F^*=\{S\in F:0\notin S\}$. Ordinary full fibres have size $h$, exceptional full fibres size $2h$. All displayed subtractions are natural subtraction, truncated at zero, and all quotients are integer division. If $F$ is an ordinary full fibre and $S,T\in F$, then
--
--   $$|S\cap H|=|T\cap H|.$$
--
--   Thus an ordinary fibre has a well-defined two-torsion profile.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsOrdinaryProfiles.lean, lines 73–86; source file SHA-256 8256c216c05e31a8b906a7995786f22d09fd15ab7049e1a9f6c0763f1c34c435; theorem Couret.STROBO2TORS.ordinaryFibre_inter_twoTorsion_card_constant

import Aesop
import Definitions.hex_d9.hex_0c.Def_Couret_Strobo2TorsOrdinaryProfiles_c4120e11e59a
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_61.hex_b3.Thm_Couret_STROBO2TORS_inter_twoTorsion_translate
import Theorems.hex_3a.hex_06.Thm_Couret_STROBO2TORS_ordinaryFibre_eq_orbit
import Definitions.hex_38.hex_b3.Def_Couret_Strobo2TorsZeroFreeAll_270e04a89080

set_option autoImplicit false

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

section Finite

variable [Fintype G]

theorem ordinaryFibre_inter_twoTorsion_card_constant
    (F : Finset (Finset G))
    (hF : F ∈ (ordinaryFibres : Finset (Finset (Finset G))))
    (S T : Finset G) (hS : S ∈ F) (hT : T ∈ F) :
    (S ∩ (twoTorsion : Finset G)).card =
      (T ∩ (twoTorsion : Finset G)).card := by sorry






end Finite
end Couret.STROBO2TORS
