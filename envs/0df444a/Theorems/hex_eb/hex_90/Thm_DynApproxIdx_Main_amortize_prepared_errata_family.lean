-- Prove2me | Theorems.hex_eb.hex_90.Thm_DynApproxIdx_Main_amortize_prepared_errata_family
-- name    : DynApproxIdx.Main.amortize_prepared_errata_family
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:54:36.020788+00:00
-- url     : https://prove2.me/theorems/eb901edd-99c6-5eae-8b8f-d8ae94171ea5
-- title:
--   Per-identifier storage reserve for a full static edit or substitution indexing layer
-- statement:
--   In every actual precomputed dictionary family, unchanged-budget children preserve at most the initial identifier multiplicity. For every positive monotone lower-budget storage bound, the direct and recursive dictionary charges together with all unchanged-budget child reserves fit in 24 copies of the original rank reserve per original identifier occurrence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction and space.

import Definitions.hex_07.hex_0d.Def_DynApproxIdx_Main_PreparedStorageWork

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.StaticBucketStorage DynApproxIdx.Main.PreparedLightChildren DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.PreparedStorageWork

theorem amortize_prepared_errata_family (substitutions : Bool) (xs : List Entry) (id : ℕ) (r : Word)
    (F : ℕ → ℕ) (mon : Monotone F) (one : ∀ i,1≤F i) :
    let f := familyFor substitutions r xs
    storage id (fun _ => 1) f.child ≤ copiesOf id xs ∧
    storage id (fun _ => 1) ([xs]++f.direct) +
      storage id (fun s => F (rank s.length)) f.lower +
      24*storage id (prior F) f.child ≤ 24*copiesOf id xs*inclusive F xs := by sorry
end DynApproxIdx.Main
