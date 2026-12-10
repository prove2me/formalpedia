-- Prove2me | Theorems.hex_e7.hex_11.Thm_HypergraphBlowupCore_sumInt_nonneg
-- name    : HypergraphBlowupCore.sumInt_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:12:23.094258+00:00
-- url     : https://prove2.me/theorems/e7115694-e6d9-5804-8417-4bbb473e834a
-- title:
--   Sum Int nonneg (ARR-2026-5YWR6ZMHE98PQBAM)
-- statement:
--   Formalized theorem `HypergraphBlowupCore.sumInt_nonneg` from **Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs** (`ARR-2026-5YWR6ZMHE98PQBAM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L77-L85

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.sumInt_nonneg (n : Nat) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumInt n f := by sorry
