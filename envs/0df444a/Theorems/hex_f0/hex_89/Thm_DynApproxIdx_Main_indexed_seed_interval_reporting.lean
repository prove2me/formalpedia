-- Prove2me | Theorems.hex_f0.hex_89.Thm_DynApproxIdx_Main_indexed_seed_interval_reporting
-- name    : DynApproxIdx.Main.indexed_seed_interval_reporting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:25:42.413906+00:00
-- url     : https://prove2.me/theorems/f08986b1-59d0-54b0-bf25-f8ec51136db4
-- title:
--   Indexed interval existence and complete output-sensitive occurrence reporting
-- statement:
--   After one pattern partition and one global rectangle search, interval emptiness is decided by one logarithmic seed-array probe and boundedly many indexed short-window tests, independent of the interval width. Dyadic reporting returns each true start exactly once, testing at most one plus twice the log-height times the number of returned starts.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7 and 9. An alternative to the extended-block reporting subroutine that exploits the bounded physical edge anchors of a clipped substring.

import Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals

namespace DynApproxIdx.Main

open DynApproxIdx.Main.AnchorRect DynApproxIdx.Main.ReportingIntervals DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE PMEdits.Main

theorem indexed_seed_interval_reporting (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        ∀ (names : List ParseSymbol), (∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names) →
          (∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) →
        let p:=layer v
        let globalTrace:=AnchorRect.trace κ k v P T p (TL v) alpha reach
        let keys:=seedArray globalTrace
        let cuts:=splitWords p alpha
        let A:=encode names (build (P.map ParseSymbol.letter) ops)
        let B:=encode names (build (T.map ParseSymbol.letter) ops)
        (∀ lo hi, lo ≤ hi → hi ≤ T.length →
          let e:=min T.length (hi+(P.length-k))
          let V:=frag T lo e
          ∀ localLayer : ℕ → List ParseSymbol, CompressionPath localLayer 0 ops →
            localLayer 0=V.map ParseSymbol.letter → (localLayer ops.length).length ≤ 1 →
            (ReportingIntervals.check κ A B P.length T.length keys cuts (localLayer v) v alpha reach k lo hi=true ↔
              ∃ a∈queryPositions k P T κ, lo ≤ a ∧ a ≤ hi) ∧
            (seedProbe keys lo hi).2.length ≤ Nat.clog 2 (globalTrace.seeds.card+1) ∧
            (options cuts (localLayer v) v alpha reach k lo hi).length ≤
              (2*(v+reach+1))*(2*(alpha+1))*cuts.length*(4*k+1)+(2*k+1)) ∧
        ∀ pieces : ℕ → ℕ → ℕ → List ParseSymbol,
          (∀ lo hi, lo ≤ hi → hi ≤ T.length →
            let V:=frag T lo (min T.length (hi+(P.length-k)))
            CompressionPath (pieces lo hi) 0 ops ∧ pieces lo hi 0=V.map ParseSymbol.letter ∧
              (pieces lo hi ops.length).length ≤ 1) →
          let test:=fun lo hi => ReportingIntervals.check κ A B P.length T.length keys cuts (pieces lo hi v) v alpha reach k lo hi
          let result:=bisect test (Nat.clog 2 (T.length+1)) 0 (T.length+1)
          result.1.Nodup ∧ (∀ x, x∈result.1 ↔ x∈queryPositions k P T κ) ∧
            result.2 ≤ 1+2*Nat.clog 2 (T.length+1)*result.1.length := by sorry

end DynApproxIdx.Main
