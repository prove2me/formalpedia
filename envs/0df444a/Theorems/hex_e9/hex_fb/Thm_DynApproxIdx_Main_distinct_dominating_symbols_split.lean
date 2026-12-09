-- Prove2me | Theorems.hex_e9.hex_fb.Thm_DynApproxIdx_Main_distinct_dominating_symbols_split
-- name    : DynApproxIdx.Main.distinct_dominating_symbols_split
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:30:33.825391+00:00
-- url     : https://prove2.me/theorems/e9fb75a4-3505-52e2-a641-35879ea21e81
-- title:
--   Distinct dominating symbols yield synchronized run anchors and an optimal edit split
-- statement:
--   Construct an ordered optimal block alignment of the actual occurrence and provide the complete synchronized mark set, its two exact projections, and the uncovered-token budgets. If two distinct labels occur among all dominating nodes, even in different blocks, a single matched pair lies near the end of its own run in both full parses. Its pattern node belongs to the prescribed split set and its two real right endpoints divide the edit cost optimally.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14 and Claim 7.16, pp. 37–39, original lines 1501–1516 and 1530–1555. The full distinct-dominating-symbol branch, including distinct symbols in different aligned stiffeners.

import Definitions.hex_94.hex_9a.Def_DynApproxIdx_Main_AlignedStiffenerMarks

namespace DynApproxIdx.Main

open PMEdits.Main

theorem distinct_dominating_symbols_split (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1) :
    let beta := (I.length+ed P X)*(2*ops.length+1)+ed P X
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ t∈J, t.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ v ≤ ops.length ∧
      (∃ x∈J, x∈I ∧ patternLevelOracle P ops x.1 x.2=v) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let M := alignedStiffenerMarks P ops v J T
      PS=M.image (fun z => fragmentOwner (PL v) z.1) ∧ TS=M.image (fun z => fragmentOwner (TL v) (A.length+z.2)) ∧
      (∀ z∈M, AlignedMarkEnds P X A (PL v) (TL v) z) ∧ (∀ u∈M, ∀ t∈M, u.1 ≤ t.1 → u.2 ≤ t.2) ∧
      ((fragmentHat (PL v) 0 P.length) \ PS).card ≤ beta ∧ ((fragmentHat (TL v) A.length X.length) \ TS).card ≤ beta ∧
      ((∃ i∈PS, ∃ j∈PS, (PL v)[i]?≠(PL v)[j]?) →
        ∃ (pi ti p q : ℕ) (sym : ParseSymbol), pi∈PS ∧ ti∈TS ∧ pi∈patternSplitNodes (PL v) beta ∧
          NearRunEnd (PL v) pi beta ∧ NearRunEnd (TL v) ti beta ∧
          (PL v)[pi]?=some sym ∧ (TL v)[ti]?=some sym ∧
          (fragmentSpelling ((PL v).take (pi+1))).length=p ∧
          (fragmentSpelling ((TL v).take (ti+1))).length=A.length+q ∧
          0<p ∧ p ≤ P.length ∧ 0<q ∧ q ≤ X.length ∧
          ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X) := by sorry

end DynApproxIdx.Main
