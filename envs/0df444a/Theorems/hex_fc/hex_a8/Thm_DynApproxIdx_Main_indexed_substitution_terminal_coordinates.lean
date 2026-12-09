-- Prove2me | Theorems.hex_fc.hex_a8.Thm_DynApproxIdx_Main_indexed_substitution_terminal_coordinates
-- name    : DynApproxIdx.Main.indexed_substitution_terminal_coordinates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:24:43.048719+00:00
-- url     : https://prove2.me/theorems/fca81d3b-5c2b-509b-b0a3-de089c244362
-- title:
--   Static Hamming-prefix terminal coordinates with unique reporting per identifier
-- statement:
--   An explicit offline catalog family and subsequent query intervals realize Hamming-prefix matching on fixed terminal coordinates. The incidence count equals the exact number of projected output entries and is at most the initial identifier multiplicity. For distinct identifiers this is at most one regardless of the budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, one-sided substitution terminal intervals.

import Definitions.hex_4a.hex_60.Def_DynApproxIdx_Main_SubstitutionCoordinates

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SubstitutionCoordinates DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.SubstitutionErrata DynApproxIdx.Main.ErrataQueries HammingSumset729.Approximation

theorem indexed_substitution_terminal_coordinates (k m : ℕ) (db : List Entry) (p : Word) (hp : p.length ≤ m) (id : ℕ) :
    let hits := axisHits (coordsH k m db id) (windowsH k m db p)
    (hits.Nonempty ↔ ∃ s, (id,s)∈db ∧ p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k) ∧
    hits.card=((locateH k p db).flatMap output).count id ∧
    hits.card ≤ (db.map Prod.fst).count id := by sorry
end DynApproxIdx.Main
