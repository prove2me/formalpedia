-- Prove2me | Theorems.hex_f1.hex_93.Thm_HypergraphBlowupCore_sumInt_congr
-- name    : HypergraphBlowupCore.sumInt_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:11:22.537216+00:00
-- url     : https://prove2.me/theorems/f193bb3f-2cc7-56c2-967c-6495fe829966
-- title:
--   Sum Int congr (ARR-2026-5YWR6ZMHE98PQBAM)
-- statement:
--   Formalized theorem `HypergraphBlowupCore.sumInt_congr` from **Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs** (`ARR-2026-5YWR6ZMHE98PQBAM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L31-L38

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.sumInt_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumInt n f = sumInt n g := by sorry
