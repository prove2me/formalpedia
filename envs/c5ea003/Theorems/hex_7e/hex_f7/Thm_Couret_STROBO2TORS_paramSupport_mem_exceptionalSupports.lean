-- Prove2me | Theorems.hex_7e.hex_f7.Thm_Couret_STROBO2TORS_paramSupport_mem_exceptionalSupports
-- name    : Couret.STROBO2TORS.paramSupport_mem_exceptionalSupports
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:01:56.386073+00:00
-- url     : https://prove2.me/theorems/7ef72ac2-3f8c-4e44-b14d-a574ff4ddea9
-- title:
--   Nonzero two- and three-torsion parameters give exceptional supports
-- statement:
--   Let $G$ be a finite abelian group. Write $H=G[2]=\{u:2u=0\}$, $K=G[3]=\{v:3v=0\}$, $h=|H|$, $t=|K|$, $n=|G|$, and $q=|2G|$. For a triple support $S$, let $\mathcal F(S)$ be all three-element supports having the same ordered pair-sum counts, and $\mathcal O(S)=\{S+u:u\in H\}$. An ordinary fibre has size $h$; an exceptional fibre has size $2h$. For any fibre $F$, put $F^\circ=\{S\in F:0\notin S\}$. Put $P(a,d,v)=\{a,a+v,a+v+d\}$. For $a\in G$, $d\in H\setminus\{0\}$ and $v\in K\setminus\{0\}$,
--
--   $$P(a,d,v)\text{ is exceptional}.$$
--
--   This describes the finite triple-support square fibres.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsEnumeration.lean, lines 181–193; source file SHA-256 c5994a3923540d425df056cc4b93ff327cc2020eebfa6a424ceca158f26761bc; theorem Couret.STROBO2TORS.paramSupport_mem_exceptionalSupports

import Aesop
import Definitions.hex_fd.hex_d8.Def_Couret_Strobo2TorsEnumeration_d0ac93e4ff30
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_0d.hex_3b.Thm_Couret_STROBO2TORS_exceptional_param_genuine
import Theorems.hex_46.hex_de.Thm_Couret_STROBO2TORS_mem_exceptionalSupports
import Theorems.hex_ad.hex_8d.Thm_Couret_STROBO2TORS_paramSupport_card
import Definitions.hex_20.hex_20.Def_Couret_Strobo2TorsCardinality_32b8061f8d58
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

open scoped BigOperators

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]















section Finite

variable [Fintype G]

theorem paramSupport_mem_exceptionalSupports (a d v : G)
    (hd : d + d = 0) (hd0 : d ≠ 0)
    (hv : (v + v) + v = 0) (hv0 : v ≠ 0) :
    paramSupport ((a, d), v) ∈ (exceptionalSupports : Finset (Finset G)) := by sorry








































































end Finite
end Couret.STROBO2TORS
