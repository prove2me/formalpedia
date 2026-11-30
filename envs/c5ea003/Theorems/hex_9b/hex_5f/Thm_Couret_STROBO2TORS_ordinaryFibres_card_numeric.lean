-- Prove2me | Theorems.hex_9b.hex_5f.Thm_Couret_STROBO2TORS_ordinaryFibres_card_numeric
-- name    : Couret.STROBO2TORS.ordinaryFibres_card_numeric
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:53:06.810195+00:00
-- url     : https://prove2.me/theorems/9b5fa409-247c-48c2-bf0a-851427b4b394
-- title:
--   A closed count of ordinary full square fibres
-- statement:
--   Let $G$ be a finite abelian group, $N=|G|$, $H=G[2]=\{u:2u=0\}$, $h=|H|$, $t=|G[3]|$, and $D=|2G|$. Write $R_S(z)$ for the ordered pair-sum count of a finite support $S$, $F(S)=\{T:|T|=3,R_T=R_S\}$, $O(S)=\{S+u:u\in H\}$, and $F^*=\{S\in F:0\notin S\}$. Ordinary full fibres have size $h$, exceptional full fibres size $2h$. All displayed subtractions are natural subtraction, truncated at zero, and all quotients are integer division. Let $O$ be the number of ordinary full triple square fibres. Then
--
--   $$O=\binom N3/h-2\left((N/h)(h-1)((t-1)/2)\right).$$
--
--   The expression uses natural integer arithmetic, including truncated subtraction.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsEnumeration.lean, lines 575–580; source file SHA-256 c5994a3923540d425df056cc4b93ff327cc2020eebfa6a424ceca158f26761bc; theorem Couret.STROBO2TORS.ordinaryFibres_card_numeric

import Aesop
import Definitions.hex_fd.hex_d8.Def_Couret_Strobo2TorsEnumeration_d0ac93e4ff30
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_e4.hex_c4.Thm_Couret_STROBO2TORS_exceptionalFibres_card_numeric
import Theorems.hex_ed.hex_48.Thm_Couret_STROBO2TORS_tripleSupports_weighted_card
import Theorems.hex_dd.hex_38.Thm_Couret_STROBO2TORS_twoTorsion_card_pos
import Definitions.hex_20.hex_20.Def_Couret_Strobo2TorsCardinality_32b8061f8d58
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

open scoped BigOperators

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]















section Finite

variable [Fintype G]

theorem ordinaryFibres_card_numeric :
    (ordinaryFibres : Finset (Finset (Finset G))).card =
      (Fintype.card G).choose 3 / (twoTorsion : Finset G).card -
        2 * ((Fintype.card G / (twoTorsion : Finset G).card) *
          ((twoTorsion : Finset G).card - 1) * (((threeTorsion : Finset G).card - 1) / 2)) := by sorry


end Finite
end Couret.STROBO2TORS
