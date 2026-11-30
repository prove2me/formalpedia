-- Prove2me | Theorems.hex_f8.hex_34.Thm_Freiman_section14_s0004_records_1728_1760
-- name    : Freiman.section14_s0004_records_1728_1760
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:53:16.795885+00:00
-- url     : https://prove2.me/theorems/f834d46e-fcb3-46c2-b23c-a69a15ac1551
-- title:
--   Freiman.section14_s0004_records_1728_1760
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1728).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1728_1760 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1728).take 32, section14RecordValid section14Catalog 4 r := by sorry
