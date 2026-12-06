-- Prove2me | Theorems.hex_e8.hex_57.Thm_ssc_set_cover_sparse_stream
-- name    : ssc_set_cover_sparse_stream
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:18.508866+00:00
-- url     : https://prove2.me/theorems/e857405c-ce5c-55cc-bf9f-b9be1c5a8ce2
-- title:
--   Minimum covers in the actual output stream
-- statement:
--   A cover meeting the budget exists precisely when a streamed sparse instance contains one meeting that budget.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1, Lemma 4.1

import Definitions.hex_d6.hex_be.Def_SscCoverStream
open Ssc

theorem ssc_set_cover_sparse_stream {n m k ell d : ℕ} (sets : Fin m→Finset (Fin n))
    (arity : ∀j,(sets j).card≤k) (hd : 0<d) (bound : (Finset.range (k*ell+1)).sum (fun j=>n.choose j)<d^ell) :
    let xs := CoverStream.instances sets ell (min m (ell*d))
    xs.length<d^ell ∧ (∀C∈xs,C.card<2*ell*d) ∧
      ∀r,(∃S : Finset (Fin m),covered sets S=Finset.univ ∧ S.card≤r) ↔
        ∃C∈xs,∃T⊆C,covered sets T=Finset.univ ∧ T.card≤r := by sorry
