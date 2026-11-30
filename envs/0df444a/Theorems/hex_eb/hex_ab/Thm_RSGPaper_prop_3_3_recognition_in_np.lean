-- Prove2me | Theorems.hex_eb.hex_ab.Thm_RSGPaper_prop_3_3_recognition_in_np
-- name    : RSGPaper.prop_3_3_recognition_in_np
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T22:49:04.383241+00:00
-- url     : https://prove2.me/theorems/ebabe8e7-9ea4-5bcb-b672-f956282b4653
-- title:
--   VIG, EIG and RSG recognition are in $\mathsf{NP}$
-- statement:
--   The languages of encodings of vertex involutive graphs, of edge involutive graphs, and of Riemannian symmetric graphs all belong to $\mathsf{NP}$.
--
--   A certificate lists one permutation per vertex, per edge, or per index of $V\sqcup E$; checking orders, adjacency preservation, the local conditions and the Loos law is polynomial.
--
--   **Formalization Note** $\mathsf{NP}$ is the verifier definition of the published `rsg_recognition_core` module over Mathlib's multi-stack Turing machines; the RSG part coincides with the published theorem `RSGRecognition.recognition_in_np`.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Proposition 3.3 (p. 7)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity

open RSGRecognition

namespace RSGPaper

theorem prop_3_3_recognition_in_np :
    InNP vigLanguage ∧ InNP eigLanguage ∧ InNP rsgLanguage := by sorry

end RSGPaper
