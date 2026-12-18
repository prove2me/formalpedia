-- Prove2me | Theorems.hex_f9.hex_99.Thm_DynApproxIdx_Main_static_errata_interval_decomposition
-- name    : DynApproxIdx.Main.static_errata_interval_decomposition
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T09:29:53.896488+00:00
-- url     : https://prove2.me/theorems/f9999ddc-cf01-534b-8b6b-97d038e0ea9e
-- title:
--   Correct static errata intervals and balanced equal-depth routing
-- statement:
--   For edit and Hamming distance, prove the exact per-identifier counts, valid intervals and origin of every label. Nonterminal buckets have at most half the mass. In the terminal bucket the next-letter split preserves the tally and halves the same-budget child. The terminal route and recursive allocations fit the factorial budget at base 70. This bound concerns one route, excluding native execution time.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.PairedStaticRectangles
open DynApproxIdx.Main.StaticErrataOracleIndex.S2 DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

theorem DynApproxIdx.Main.static_errata_interval_decomposition :
  (∀ (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary),
    LayerOutput edit k r p corpus db (labelsK edit (concreteHooks edit) k (entries corpus db))
      (emitK edit (concreteHooks edit) k p (entries corpus db))) ∧
  (∀ (edit : Bool) (k : ℕ) (corpus : Corpus) (db : Dictionary),
    ∀ id ∈ labelsK edit (concreteHooks edit) k (entries corpus db), ∃ h, (id,h) ∈ db) ∧
  (∀ db : List Entry, let r := MajorityReference.heavy (db.map Prod.snd)
                      let bs := bins (fun x => lcp r x.2) db
                      ∀ i ∈ weights bs, i.1 < r.length → 2 * i.2 ≤ mass (weights bs)) ∧
  (∀ (edit : Bool) (k id : ℕ) (p : Word) (db : List Entry),
    let r := MajorityReference.heavy (db.map Prod.snd)
    let bs := bins (fun e => lcp r e.2) db
    let g := ErrataBuckets.splitAt bs (lcp r p)
    lcp r p = r.length →
    terminalSearch edit k id (p.drop r.length) (terminalRows db) =
      tally id (atQuery edit k r p) (middle bs g)) ∧
  (∀ (edit : Bool) (db : List Entry) (x : ℕ) (p : Word),
    2 * (NextLetter.dispatch edit x p (terminalRows db)).2.2.length ≤ (terminalRows db).length) ∧
  (∀ (k N : ℕ) (edit : Bool) (x : ℕ) (p : Word) (db : List Entry),
    db.length ≤ N → 2 ≤ N → k+1 ≤ Nat.log 2 N →
    (terminalCharge 14 k edit x p db : ℝ) ≤ PairedResources.F 70 (Real.logb 2 N) (k+1)) := by sorry
