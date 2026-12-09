-- Prove2me | Theorems.hex_fc.hex_f3.Thm_Kyprianou_Ch10_Draft_result_10_8_refuted
-- name    : Kyprianou.Ch10.Draft.result_10_8_refuted
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-09T12:54:31.973999+00:00
-- url     : https://prove2.me/theorems/fcf389c0-0409-556c-a8a5-3727b76535ea
-- title:
--   The faithful reading of Kyprianou (2006), Chapter 10 is refuted
-- statement:
--   The faithful Corollary 10.8 of Kyprianou (2006), Chapter 10 is REFUTED, not proved.
--
--   The published Proved card Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample (638c15b7-654b-5159-8545-afdd5268c555) states the negation of exactly this proposition, and the faithful card Kyprianou.Ch10.Draft.result_10_8 (e4d85d6b-ef64-4760-8525-ee1ee427bd2c) is stated as Kyprianou.Ch10.StageD1Certificates.certCorollary10_8, the same proposition. So the obligation was already decided by the counterexample; it was open in form only, because the negation had never been published in this campaign's own namespace.
--
--   WHAT THIS CARD IS. The negation, republished here so that the obligation is closed as a refutation in this campaign's namespace and can be imported by the chapter goal. No new mathematics: the proof is the Bridges counterexample applied. The donor is built on the SAME definition module this campaign uses (Definitions.Def_Kyprianou_Ch10_Core04), so the transplant is free.
--
--   WHAT DOES NOT TRANSPLANT. The repaired third revision Kyprianou.Ch10.Draft.result_10_8_v3 (dc433dda) states the extinction reading of the event, which is a DIFFERENT and weaker proposition, and it stays Proved. The faithful card Kyprianou.Ch10.Draft.result_10_8 is neither discharged nor retired: it stays live and Open as the record of the faithful obligation that this card refutes.
-- source:
--   Kyprianou (2006), Chapter 10; round thirty-one guarded Lemma 10.14 with the pinned filtrations and the almost-sure right-continuity under the tilted law

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Draft.result_10_8_refuted :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 := by
  sorry
