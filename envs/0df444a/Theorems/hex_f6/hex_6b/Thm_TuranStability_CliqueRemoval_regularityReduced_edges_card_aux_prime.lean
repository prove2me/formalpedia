-- Prove2me | Theorems.hex_f6.hex_6b.Thm_TuranStability_CliqueRemoval_regularityReduced_edges_card_aux_prime
-- name    : TuranStability.CliqueRemoval.regularityReduced_edges_card_aux_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:57.945097+00:00
-- url     : https://prove2.me/theorems/f66b1de7-b13c-5d99-81ae-4d5601dcdc60
-- title:
--   Clique Removal: regularity Reduced edges card aux prime
-- statement:
--   Generalisation of `SimpleGraph.regularityReduced_edges_card_aux` to a uniformity parameter
--   `η ≤ ε / 8`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L77-L105
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L77-L105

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

theorem TuranStability.CliqueRemoval.regularityReduced_edges_card_aux_prime [Nonempty α] {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / 8) (hP : P.IsEquipartition)
    (hPε : P.IsUniform G η) (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P η (ε / 4)).edgeFinset : ℝ)
      < ε * (card α ^ 2 : ℕ) := by sorry

alias «CliqueRemoval».«regularityReduced_edges_card_aux'» := TuranStability.CliqueRemoval.regularityReduced_edges_card_aux_prime
