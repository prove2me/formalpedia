-- Prove2me | Theorems.hex_26.hex_91.Thm_Couret_STROBO2TORS_exceptionalSupportsProfile_one_card
-- name    : Couret.STROBO2TORS.exceptionalSupportsProfile_one_card
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:16:22.806204+00:00
-- url     : https://prove2.me/theorems/2691e6a3-5bb2-4761-9e5c-c9d1cdc24c6d
-- title:
--   Number of exceptional supports in profile one
-- statement:
--   Let $G$ be a finite abelian group. Write $H=G[2]=\{x:2x=0\}$, $K=G[3]=\{x:3x=0\}$, $n=|G|$, $h=|H|$, and $t=|K|$. For a finite support $S$, let $Q_S(z)$ count ordered pairs in $S^2$ with sum $z$, let $F(S)$ be its fibre among three-element supports, and put $S+u=\{x+u:x\in S\}$. The exceptional support family with exactly one point in $H$ has cardinality $$|\mathcal S_{\mathrm{exc},1}|=h(h-1)(t-1).$$
--
--   This holds also when either nonzero torsion family is empty.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/Strobo2TorsOrdinaryCount.lean, lines 352–367; source file SHA-256 36abdb7751662075f2a7470be2d1ccb52e577e35046510b06cdd5f29e66531f2; theorem Couret.STROBO2TORS.exceptionalSupportsProfile_one_card

import Aesop
import Definitions.hex_3c.hex_ac.Def_Couret_Strobo2TorsOrdinaryCount_88997e4d335a
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Theorems.hex_dd.hex_6e.Thm_Couret_STROBO2TORS_exceptionalParamsProfile_one_eq
import Theorems.hex_17.hex_54.Thm_Couret_STROBO2TORS_exceptionalSupportsProfile_eq_params_image
import Theorems.hex_48.hex_7e.Thm_Couret_STROBO2TORS_mem_threeTorsion
import Theorems.hex_21.hex_02.Thm_Couret_STROBO2TORS_paramSupport_injective_on_exceptionalParams
import Definitions.hex_d9.hex_0c.Def_Couret_Strobo2TorsOrdinaryProfiles_c4120e11e59a

set_option autoImplicit false

namespace Couret.STROBO2TORS

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

section Finite

variable [Fintype G]

























/-! ## Exceptional-support strata through their unique parameters -/







/-! ## Arithmetic classification of each exceptional parameter profile -/







/-! ## First explicit exceptional parameter count (one two-torsion vertex) -/

theorem exceptionalSupportsProfile_one_card :
    (exceptionalSupportsProfile (G := G) 1).card =
      (twoTorsion : Finset G).card *
        ((twoTorsion : Finset G).card - 1) *
        ((threeTorsion : Finset G).card - 1) := by sorry



/-! ## Second exceptional support profile via an involution on raw parameters -/













/-! ## Closed numerical counts of ordinary profile-one and profile-two fibres -/





end Finite
end Couret.STROBO2TORS
