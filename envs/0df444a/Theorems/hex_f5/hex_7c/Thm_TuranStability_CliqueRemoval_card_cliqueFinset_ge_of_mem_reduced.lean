-- Prove2me | Theorems.hex_f5.hex_7c.Thm_TuranStability_CliqueRemoval_card_cliqueFinset_ge_of_mem_reduced
-- name    : TuranStability.CliqueRemoval.card_cliqueFinset_ge_of_mem_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:58.898151+00:00
-- url     : https://prove2.me/theorems/f57cbc6f-aadb-5bb3-8cda-064d2721c944
-- title:
--   Clique Removal: card clique Finset ge of mem reduced
-- statement:
--   An `r`-clique of the reduced graph yields many `r`-cliques of `G`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L108-L144
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L108-L144

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem TuranStability.CliqueRemoval.card_cliqueFinset_ge_of_mem_reduced {r B : ℕ} {ε η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hηd : 2 * r * η ≤ d ^ (r - 1)) (hdη : d + η ≤ ε / 4) (hP₁ : P.IsEquipartition)
    (hP₃ : #P.parts ≤ B) {t : Finset α}
    (ht : (G.regularityReduced P η (ε / 4)).IsNClique r t) :
    d ^ r.choose 2 / 2 ^ r * (card α / (2 * B : ℝ)) ^ r ≤ #(G.cliqueFinset r) := by sorry

alias «CliqueRemoval».«card_cliqueFinset_ge_of_mem_reduced» := TuranStability.CliqueRemoval.card_cliqueFinset_ge_of_mem_reduced
