-- Prove2me | Theorems.hex_fb.hex_7e.Thm_SumsDifferences_CoupledForms_HS_eq_HL4
-- name    : SumsDifferences.CoupledForms.HS_eq_HL4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:11.672162+00:00
-- url     : https://prove2.me/theorems/fb7ee125-f679-4b2e-bf37-c1acde7d5f3e
-- title:
--   Coupled Forms: HS eq HL4
-- statement:
--   Width-four version of `HS_eq_HL2`: variables `((cv₁ j, cv₂ j), (cv₃ j, cv₄ j))`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsPairs.lean#L68-L112
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsPairs.lean#L68-L112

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

theorem SumsDifferences.CoupledForms.HS_eq_HL4 (Γ : Finset (G × G)) (cv₁ cv₂ cv₃ cv₄ : Fin 5 → V4) (Ls : List (Fin 5)) :
    HS (Γ ×ˢ Γ) (pw Γ)
        (fun j q => ((form (cv₁ j) q, form (cv₂ j) q), (form (cv₃ j) q, form (cv₄ j) q))) Ls.toFinset
      = HL Γ (Ls.map cv₁ ++ Ls.map cv₂ ++ Ls.map cv₃ ++ Ls.map cv₄) := by sorry
