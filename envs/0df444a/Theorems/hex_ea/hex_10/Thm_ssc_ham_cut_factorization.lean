-- Prove2me | Theorems.hex_ea.hex_10.Thm_ssc_ham_cut_factorization
-- name    : ssc_ham_cut_factorization
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:28.025089+00:00
-- url     : https://prove2.me/theorems/ea10126d-2306-5198-b52c-373ba080ecc5
-- title:
--   Factorization of the binary connectivity matrix by cuts
-- statement:
--   Over the field of two elements the connectivity indicator of the union of two edge relations is the inner product of their rooted cut-incidence rows. The result applies to disconnected relations and isolated vertices.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 11

import Definitions.hex_b9.hex_7c.Def_SscHamCuts

open Ssc Ssc.HamCuts

theorem ssc_ham_cut_factorization {V R C : Type*} [Fintype V] [DecidableEq V] [Fintype R] [Fintype C] (root : V)
    (rows : R → EdgeRelation V) (cols : C → EdgeRelation V) :
    table root rows cols=cutIncidence root rows * (cutIncidence root cols).transpose := by sorry
