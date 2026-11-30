-- Prove2me | Theorems.hex_f0.hex_ca.Thm_RSGPaper_thm_3_5_kneser_not_rsg
-- name    : RSGPaper.thm_3_5_kneser_not_rsg
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:02:15.992649+00:00
-- url     : https://prove2.me/theorems/f0caeb99-6c01-5328-baec-7f4ae8065005
-- title:
--   $\mathrm{KG}(7,3)$ is EIG and VIG but not RSG
-- statement:
--   Let $\mathrm{KG}(7,3)$ be the Kneser graph whose vertices are the $3$-element subsets of a $7$-element set, two being adjacent when disjoint. Then $\mathrm{KG}(7,3)$ is connected, edge involutive and vertex involutive, but admits no compatible edge system; in particular it is not a Riemannian symmetric graph.
--
--   The example shows that the two local conditions do not imply global compatibility.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 3.5 (p. 8)

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure

open RSGRecognition

namespace RSGPaper

theorem thm_3_5_kneser_not_rsg :
    kneser73.Connected ∧ IsEIG kneser73 ∧ IsVIG kneser73 ∧
      ¬ HasSystem kneser73 IndexKind.edge ∧ ¬ IsRSG kneser73 := by sorry

end RSGPaper
