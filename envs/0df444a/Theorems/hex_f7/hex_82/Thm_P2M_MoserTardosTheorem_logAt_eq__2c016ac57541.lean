-- Prove2me | Theorems.hex_f7.hex_82.Thm_P2M_MoserTardosTheorem_logAt_eq__2c016ac57541
-- name    : P2M_MoserTardosTheorem_logAt_eq__2c016ac57541
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:36:29.213024+00:00
-- url     : https://prove2.me/theorems/f78292cd-4eb7-50d6-bf6b-b94ed2873df9
-- title:
--   P2 M Moser Tardos Theorem log At eq  2c016ac57541: P2 M Moser Tardos Theorem log At eq  2c016ac57541
-- statement:
--   The P2 M Moser Tardos Theorem log At eq  2c016ac57541 construction uses the P2 M Moser Tardos Theorem log At eq  2c016ac57541 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L146-L152
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L146-L152

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}

theorem P2M_MoserTardosTheorem_logAt_eq__2c016ac57541 (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω')) :
    logAt vbl ev = (inst vbl ev hdep).logAt := by sorry

alias «MoserTardosTheorem».«logAt_eq'» := P2M_MoserTardosTheorem_logAt_eq__2c016ac57541
