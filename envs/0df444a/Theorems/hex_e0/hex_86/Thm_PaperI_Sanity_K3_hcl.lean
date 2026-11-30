-- Prove2me | Theorems.hex_e0.hex_86.Thm_PaperI_Sanity_K3_hcl
-- name    : PaperI.Sanity.K3_hcl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:06:40.56305+00:00
-- url     : https://prove2.me/theorems/e0861776-2c0d-44d6-b9f4-acd738ce35f1
-- title:
--   Sanity: K3 hcl
-- statement:
--   The Sanity construction uses the K3 hcl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L54-L55
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L54-L55

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.K3_hcl : ∀ i j : Fin 3, i ≠ j →
    (⊤ : SimpleGraph (Fin 3)).Adj (eK3 (Sum.inl i)) (eK3 (Sum.inl j)) := by sorry
