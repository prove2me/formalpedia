-- Prove2me | Theorems.hex_b7.hex_7b.Thm_Couret_STROBO2TORS_exceptionalFibres_filter_reduced_eq
-- name    : Couret.STROBO2TORS.exceptionalFibres_filter_reduced_eq
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:13:52.374659+00:00
-- url     : https://prove2.me/theorems/b77b9a4e-6076-4555-909b-3afd43eb141d
-- title:
--   Reduced exceptional fibres are exactly those hit by zero
-- statement:
--   Let $G$ be a finite abelian group. Write $H=G[2]=\{u:2u=0\}$, $K=G[3]=\{v:3v=0\}$, $h=|H|$, $t=|K|$, $n=|G|$, and $q=|2G|$. For a triple support $S$, let $\mathcal F(S)$ be all three-element supports having the same ordered pair-sum counts, and $\mathcal O(S)=\{S+u:u\in H\}$. An ordinary fibre has size $h$; an exceptional fibre has size $2h$. For any fibre $F$, put $F^\circ=\{S\in F:0\notin S\}$. Let $\mathcal E_{\rm hit}$ consist of exceptional fibres containing some support that contains zero. Then
--
--   $$\{F\in\mathcal E:|F^\circ|=2h-2\}=\mathcal E_{\rm hit}.$$
--
--   This describes the finite triple-support square fibres.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsZeroFree.lean, lines 381–396; source file SHA-256 5b8447d710c8e734bf9ff71c397ece8eebe34e569041c803c65dea8a9c580a24; theorem Couret.STROBO2TORS.exceptionalFibres_filter_reduced_eq

import Aesop
import Definitions.hex_fe.hex_38.Def_Couret_Strobo2TorsZeroFree_13701bff33aa
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_01.hex_3a.Thm_Couret_STROBO2TORS_exceptionalFibres_member_card
import Theorems.hex_7b.hex_da.Thm_Couret_STROBO2TORS_exceptionalFibres_zeroFree_card
import Theorems.hex_dd.hex_38.Thm_Couret_STROBO2TORS_twoTorsion_card_pos
import Theorems.hex_e5.hex_20.Thm_Couret_STROBO2TORS_zeroContainingExceptionalSupports_preimage
import Definitions.hex_fd.hex_d8.Def_Couret_Strobo2TorsEnumeration_d0ac93e4ff30
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false

open scoped BigOperators

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]



section Finite

variable [Fintype G]

theorem exceptionalFibres_filter_reduced_eq :
    (exceptionalFibres : Finset (Finset (Finset G))).filter
      (fun F => (withoutZero F).card = 2 * (twoTorsion : Finset G).card - 2) =
      zeroHitExceptionalFibres := by sorry














end Finite
end Couret.STROBO2TORS
