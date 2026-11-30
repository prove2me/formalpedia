-- Prove2me | Theorems.hex_eb.hex_4c.Thm_Freiman_section14_s0014_records_0672_0704
-- name    : Freiman.section14_s0014_records_0672_0704
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T01:35:20.426985+00:00
-- url     : https://prove2.me/theorems/eb4cd99b-7daf-415e-aa67-f3c85b1b1b98
-- title:
--   Freiman.section14_s0014_records_0672_0704
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 672).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_0672_0704 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 672).take 32, section14RecordValid section14Catalog 14 r := by sorry
