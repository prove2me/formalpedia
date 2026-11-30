-- Prove2me | Theorems.hex_e2.hex_67.Thm_MoserTardos_pE_split
-- name    : MoserTardos.pE_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:07.839327+00:00
-- url     : https://prove2.me/theorems/e2673039-8762-4007-9ba1-ee47f241e3cd
-- title:
--   Moser Tardos: p E split
-- statement:
--   Expectation in a product space, with the coordinates split along a predicate.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L32-L41
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean#L32-L41

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}

theorem MoserTardos.pE_split (p : κ → Prop) [DecidablePred p] (F : (κ → α) → ℝ) :
    pE Q F = ∑ a : ({k // p k} → α), ∑ b : ({k // ¬ p k} → α),
      ((∏ k : {k // p k}, Q k (a k)) * ∏ k : {k // ¬ p k}, Q k (b k)) *
        F ((Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (a, b)) := by sorry
