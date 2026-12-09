-- Prove2me | Theorems.hex_fa.hex_4a.Thm_DynApproxIdx_Main_native_local_edit_anchors
-- name    : DynApproxIdx.Main.native_local_edit_anchors
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:11:27.226839+00:00
-- url     : https://prove2.me/theorems/fa4a272c-97cb-591e-9df0-dddc5a5e344e
-- title:
--   Native pattern partition and bounded local anchor strings for every edit occurrence
-- statement:
--   The actual 196-instruction partition oracle selects a single pattern layer and bounded candidate set serving all text occurrences. Each occurrence either yields a genuine later occurrence or splits optimally at an actual text anchor, with the two parts occurring as a suffix and a prefix of its two fixed local run-context strings. Both stored neighborhoods satisfy a query-independent run bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, original lines 1468–1497 and 1620–1631. A local variant using neighborhoods defined by the exact number of run transitions in the selected parse layer, with the original native balanced-partition machine.

import Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext
import Definitions.hex_85.hex_17.Def_DynApproxIdx_Main_NativeSweep

namespace DynApproxIdx.Main

open PMEdits.Main

theorem native_local_edit_anchors (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) :
    let lam:=max 1 ops.length
    let slots:=5*k*lam
    let beta:=(slots+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=slots*(2*ops.length+1)+2*beta
    let f:=patternLevelOracle P ops
    ∃ (T : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      let out:=oRun balancedOracleProgram ω k P.length lam f T
      Halted balancedOracleProgram out.1 ∧ out.2 ≤ T ∧
      T ≤ 30+(4*k+10)*(lam+1)*(120+12*Nat.clog 2 P.length)+10*slots+8*lam+12 ∧
      out.1.output=(qs.flatMap fun q => [1,q.1,q.2])++[0,I.length]++(I.flatMap fun q => [q.1,q.2])++[v] ∧
      IsBMRDOutput k P.length f I v ∧ I.length ≤ slots ∧ v ≤ ops.length ∧
      (parseRuns (layer v)).length ≤ I.length*(2*ops.length+1) ∧
      (patternSplitNodes (layer v) alpha).card ≤ (slots*(2*ops.length+1)+1)*(2*alpha+1) ∧
      ∀ (X A B : List ℕ) (TL : ℕ → List ParseSymbol), ed P X ≤ k →
        CompressionPath TL 0 ops → TL 0=(A++X++B).map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        let p:=layer v
        let t:=TL v
        let text:=A++X++B
        (∃ (pi ti a b : ℕ) (sym : ParseSymbol),
          pi∈patternSplitNodes p alpha ∧ RunBoundaryAnchor t ti alpha ∧ p[pi]?=some sym ∧ t[ti]?=some sym ∧
          (fragmentSpelling (p.take (pi+1))).length=a ∧ (fragmentSpelling (t.take (ti+1))).length=A.length+b ∧
          0<a ∧ a ≤ P.length ∧ 0<b ∧ b ≤ X.length ∧ ed (frag P 0 a) (frag X 0 b)+ed (frag P a P.length) (frag X b X.length)=ed P X ∧
          (tokenRunChanges t (localRunLeft t ti reach) ti).card ≤ reach ∧
          (tokenRunChanges t ti (localRunRight t ti reach)).card ≤ reach ∧
          frag X 0 b <:+ (runAnchorWords t ti reach).1 ∧ frag X b X.length <+: (runAnchorWords t ti reach).2) ∨
        ∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          ed P (frag text start (start+X.length)) ≤ ed P X ∧ start∈Occ k P text := by sorry

end DynApproxIdx.Main
