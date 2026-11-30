-- Prove2me | Theorems.hex_d9.hex_59.Thm_Couret_STROBO2TORS_torsionOrbits_disjoint
-- name    : Couret.STROBO2TORS.torsionOrbits_disjoint
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T19:30:56.677388+00:00
-- url     : https://prove2.me/theorems/d95928ea-d510-4aa7-909c-801e96afe0e9
-- title:
--   Different ordinary classes have disjoint torsion orbits
-- statement:
--   Let $G$ be a finite abelian group. Write $H=G[2]=\{x:2x=0\}$, $K=G[3]=\{x:3x=0\}$, $n=|G|$, $h=|H|$, and $t=|K|$. For a finite support $S$, let $Q_S(z)$ count ordered pairs in $S^2$ with sum $z$, let $F(S)$ be its fibre among three-element supports, and put $S+u=\{x+u:x\in S\}$. For finite supports $S,R$ with $\neg O(S,R)$, their two-torsion translation orbits satisfy $$\operatorname{Orb}_H(S)\cap\operatorname{Orb}_H(R)=\varnothing.$$ No support-size hypothesis is separately imposed. The ordinary relation $O(S,T)$ means $T=S+u$ for some $u$ with $2u=0$.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsCardinality.lean, lines 222–238; source file SHA-256 43bb7bc977683362729a3aa2f7c214abefd9138f3283fb79ee93f0a1da784093; theorem Couret.STROBO2TORS.torsionOrbits_disjoint

import Aesop
import Definitions.hex_20.hex_20.Def_Couret_Strobo2TorsCardinality_32b8061f8d58
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Definitions.hex_2b.hex_f1.Def_Couret_Strobo2TorsCore_3589e2e5b464
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]























section Finite

variable [Fintype G]

theorem torsionOrbits_disjoint (S R : Finset G) (hne : ¬ OrdinaryPartner S R) :
    Disjoint (torsionOrbit S) (torsionOrbit R) := by sorry



























/-! ## Exceptional offsets for a fixed nonzero 2-torsion direction

This section identifies and counts possible DIFFERENCES b-a for a fixed
direction d. These offset counts are separate from the global fibre counts
proved in Strobo2TorsEnumeration and the exceptional zero-free counts proved
in Strobo2TorsZeroFree. An offset count alone is not a count of fibres.
-/























end Finite
end Couret.STROBO2TORS
