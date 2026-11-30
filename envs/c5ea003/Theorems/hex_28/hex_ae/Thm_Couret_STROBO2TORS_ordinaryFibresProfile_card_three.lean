-- Prove2me | Theorems.hex_28.hex_ae.Thm_Couret_STROBO2TORS_ordinaryFibresProfile_card_three
-- name    : Couret.STROBO2TORS.ordinaryFibresProfile_card_three
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:39:50.220558+00:00
-- url     : https://prove2.me/theorems/28aeee6b-b7cc-4fdd-8c0b-21ae04f8d8c7
-- title:
--   Ordinary fibres lying wholly in two-torsion
-- statement:
--   Let $G$ be a finite abelian group, $N=|G|$, $H=G[2]=\{u:2u=0\}$, $h=|H|$, $t=|G[3]|$, and $D=|2G|$. Write $R_S(z)$ for the ordered pair-sum count of a finite support $S$, $F(S)=\{T:|T|=3,R_T=R_S\}$, $O(S)=\{S+u:u\in H\}$, and $F^*=\{S\in F:0\notin S\}$. Ordinary full fibres have size $h$, exceptional full fibres size $2h$. All displayed subtractions are natural subtraction, truncated at zero, and all quotients are integer division. Let $O_3$ count ordinary full fibres with a member containing three points of $H$. Then
--
--   $$O_3=\binom h3/h.$$
--
--   This includes small $h$, with binomial coefficients interpreted naturally.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsOrdinaryCount.lean, lines 223–230; source file SHA-256 36abdb7751662075f2a7470be2d1ccb52e577e35046510b06cdd5f29e66531f2; theorem Couret.STROBO2TORS.ordinaryFibresProfile_card_three

import Aesop
import Definitions.hex_3c.hex_ac.Def_Couret_Strobo2TorsOrdinaryCount_88997e4d335a
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_e3.hex_30.Thm_Couret_STROBO2TORS_exceptionalSupportsProfile_three_eq_empty
import Theorems.hex_b4.hex_a7.Thm_Couret_STROBO2TORS_ordinaryFibresProfile_card_sub_div
import Definitions.hex_d9.hex_0c.Def_Couret_Strobo2TorsOrdinaryProfiles_c4120e11e59a

set_option autoImplicit false

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

section Finite

variable [Fintype G]

theorem ordinaryFibresProfile_card_three :
    (ordinaryFibresProfile (G := G) 3).card =
      ((twoTorsion : Finset G).card.choose 3) /
        (twoTorsion : Finset G).card := by sorry


/-! ## Exceptional-support strata through their unique parameters -/







/-! ## Arithmetic classification of each exceptional parameter profile -/







/-! ## First explicit exceptional parameter count (one two-torsion vertex) -/






/-! ## Second exceptional support profile via an involution on raw parameters -/













/-! ## Closed numerical counts of ordinary profile-one and profile-two fibres -/





end Finite
end Couret.STROBO2TORS
