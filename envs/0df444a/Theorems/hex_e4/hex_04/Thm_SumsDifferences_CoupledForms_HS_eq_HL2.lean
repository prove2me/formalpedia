-- Prove2me | Theorems.hex_e4.hex_04.Thm_SumsDifferences_CoupledForms_HS_eq_HL2
-- name    : SumsDifferences.CoupledForms.HS_eq_HL2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:47:46.643489+00:00
-- url     : https://prove2.me/theorems/e404c946-ccc7-545b-b25f-7a3956ea8f12
-- title:
--   Coupled Forms: HS eq HL2
-- statement:
--   `HS` of the pair-valued variables `(cv₁ j, cv₂ j)` on a subfamily listed by `Ls` equals `HL` of
--   the forms `cv₁ j` followed by the forms `cv₂ j`, `j ∈ Ls`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsPairs.lean#L41-L65
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsPairs.lean#L41-L65

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_35.hex_37.Def_SumDifference_LinearFormsPairs
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.CoupledForms
open NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.HS_eq_HL2 (Γ : Finset (G × G)) (cv₁ cv₂ : Fin 5 → V4) (Ls : List (Fin 5)) :
    HS (Γ ×ˢ Γ) (pw Γ) (fun j q => (form (cv₁ j) q, form (cv₂ j) q)) Ls.toFinset
      = HL Γ (Ls.map cv₁ ++ Ls.map cv₂) := by sorry
