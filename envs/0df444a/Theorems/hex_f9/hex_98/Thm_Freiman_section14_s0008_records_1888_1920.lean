-- Prove2me | Theorems.hex_f9.hex_98.Thm_Freiman_section14_s0008_records_1888_1920
-- name    : Freiman.section14_s0008_records_1888_1920
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T07:44:16.018984+00:00
-- url     : https://prove2.me/theorems/f9980dcb-9205-498e-bc47-c1176a48d173
-- title:
--   Freiman.section14_s0008_records_1888_1920
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 1888).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_1888_1920 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 1888).take 32, section14RecordValid section14Catalog 8 r := by sorry
