-- Prove2me | Theorems.hex_cc.hex_f7.Thm_Couret_STROBO2TORS_recoh_sign_recovery_spec
-- name    : Couret.STROBO2TORS.recoh_sign_recovery_spec
-- status  : Proved
-- author  : @alexcour
-- created : 2026-11-08T20:42:37.17189+00:00
-- url     : https://prove2.me/theorems/ccf7f477-7507-4333-a1ed-b942c0707806
-- title:
--   Sign-based recovery satisfies the translation contract
-- statement:
--   Let $G$ be an abelian group, $H=G[2]$, $P_\chi(S)=\sum_{x\in S}\chi(x)$, and $\mathcal O_B(S)=(Q_S,(P_{\chi_i}(S))_i)$, where $Q_S$ counts ordered sums and $B$ is a bank of complex additive characters. Let $B=(\chi_i)_{i\in I}$ and fixed observation $o$, and let $j:\{0,\ldots,r-1\}\to I$, $e:H\simeq\mathbb F_2^r$ satisfy $\chi_{j(a)}(u)=(-1)^{e(u)_a}$. Assume every selected probe is nonzero on every triple. The support map $f$ defined by sign recovery from those probes and observations preserves triple cardinality and satisfies $$\mathcal O_B(S+u)=o,\ |S|=3,\ u\in H\Longrightarrow f(S)=S+u.$$
--
--   This is the full defined translation-recovery specification.
-- source:
--   Alexandre Couret, Couret — Additive reconstruction: STROBO-4, singleton collisions and RECOH formal proof artifacts, https://zenodo.org/records/23980513; archive COURET_MATHEMATIQUES_20261105.zip, SHA-256 19a3b59aee930df74cab79c27b29e014843bd17179a26fef1261ed6b5a651ab7; file RECOH/lean/RecohFastDecoder.lean, lines 283–303; source file SHA-256 d84bc4908e0c9ab4ae54de4f0901e08828a787fa98a3987c63969ea57c85e8da; theorem Couret.STROBO2TORS.recoh_sign_recovery_spec

import Aesop
import Definitions.hex_e3.hex_15.Def_Couret_RecohFastDecoder_5bb89f11acce
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_bc.hex_6b.Thm_Couret_STROBO2TORS_recoh_recover_translation_eq
import Definitions.hex_bf.hex_d9.Def_Couret_RecohDecoderBounds_60ec29457baa
import Definitions.hex_ef.hex_c3.Def_Couret_RecohCyclicHalves_383c4510168a
import Definitions.hex_bf.hex_51.Def_Couret_RecohSignRecovery_71a8a4a1ce8a

set_option autoImplicit false

/-!
One-representative RECOH decoder on an explicitly supplied finite support.

The construction visits only the three-element subsets of U.  A supplied
doubling solver chooses one half-sum for each feasible edge set, and a
translation-recovery function turns the corresponding representative into
one candidate.  The final filter uses the complete labelled observation.
No enumeration of the ambient group or its two-torsion subgroup occurs in
these definitions.  Their construction needs no Fintype instance on G.

The refinement theorem proves equality with recohExactDecoder, provided U
covers the observed square support and the half-sum and recovery contracts
hold.  Sign recovery supplies the recovery contract for binary coordinates
inside any larger labelled character bank.  Complex equality remains
noncomputable here: this is a Lean refinement of the mathematical decoder,
not a verification of the external Python parser or arithmetic runtime.
-/

namespace Couret.STROBO2TORS

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]





































section FiniteRefinement

variable [Fintype G]









end FiniteRefinement

variable {r : ℕ}

local notation "H₂" => recohTorsionSubgroup (G := G) 2

theorem recoh_sign_recovery_spec {I : Type*}
    (bank : I → AddChar G ℂ) (obs : (G → ℕ) × (I → ℂ))
    (index : Fin r → I) (e : H₂ ≃+ (Fin r → ZMod 2))
    (hcoord : ∀ (u : H₂) (i : Fin r),
      bank (index i) (u : G) = if e u i = 0 then 1 else -1)
    (hnonzero : ∀ i (B : Finset G), B.card = 3 →
      recohSupportProbe (bank (index i)) B ≠ 0) :
    RecohTranslationRecoverySpec bank obs
      (recohSignRecoverSupport (fun i => bank (index i)) e (fun i => obs.2 (index i))) := by sorry




end Couret.STROBO2TORS
