-- Prove2me | Theorems.hex_de.hex_5c.Thm_DynApproxIdx_Main_dominating_hat_coverage
-- name    : DynApproxIdx.Main.dominating_hat_coverage
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:56:43.349964+00:00
-- url     : https://prove2.me/theorems/de5ce1da-7fd8-5bcc-89a2-a9ab34c68a56
-- title:
--   Dominating aligned fragments cover both actual layer hats except for O((t+k)h) tokens
-- statement:
--   At the selected maximum level of a balanced partition, both hats of an actual optimal edit alignment are covered by explicit dominating pieces except for at most (t+edit distance)(2h+1)+edit distance real token indices. The reported collections are sorted exact paired blocks, all their interior splits are optimal, and every marked token really has the symbol of a piece of a maximum-level block.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Claim 7.16, original lines 1530–1543, pp. 37–38. Explicit positional sets of dominating owners in both hats of an optimal alignment.

import Definitions.hex_4e.hex_3b.Def_DynApproxIdx_Main_DominatingHat

namespace DynApproxIdx.Main

open PMEdits.Main

/-- Claim 7.16 on both sides of an actual optimal edit alignment. The selected
blocks have matching labels and positions along the alignment and cover all
but the stated number of actual layer-token indices by dominating pieces. -/
theorem dominating_hat_coverage (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ))
    (ops : List FragmentPass) (PL TL : ℕ → List ParseSymbol)
    (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (cost : ed P X ≤ k)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1) :
    ∃ J J' : List (ℕ × ℕ), J.length=J'.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint J' ∧
      J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i < J.length) (h' : i < J'.length),
        frag P J[i].1 J[i].2=frag X J'[i].1 J'[i].2 ∧
        ∀ q < ilen J[i], ed (frag P 0 (J[i].2-q)) (frag X 0 (J'[i].2-q))+
          ed (frag P (J[i].2-q) P.length) (frag X (J'[i].2-q) X.length)=ed P X) ∧
      ((fragmentHat (PL v) 0 P.length) \ alignedDominants P ops (PL v) v 0 J).card
        ≤ (I.length+ed P X)*(2*ops.length+1)+ed P X ∧
      ((fragmentHat (TL v) A.length X.length) \ alignedDominants X ops (TL v) v A.length J').card
        ≤ (I.length+ed P X)*(2*ops.length+1)+ed P X ∧
      (∀ i∈alignedDominants P ops (PL v) v 0 J, ∃ t∈J, patternLevelOracle P ops t.1 t.2=v ∧
        ∃ c∈fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) t.1 t.2) ops, c.level=v ∧ (PL v)[i]?=some c.symbol) ∧
      (∀ i∈alignedDominants X ops (TL v) v A.length J', ∃ t∈J', patternLevelOracle X ops t.1 t.2=v ∧
        ∃ c∈fragmentCover 0 (layerSlice (X.map ParseSymbol.letter) t.1 t.2) ops, c.level=v ∧ (TL v)[i]?=some c.symbol) := by sorry

end DynApproxIdx.Main
