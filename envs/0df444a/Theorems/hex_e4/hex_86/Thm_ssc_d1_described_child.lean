-- Prove2me | Theorems.hex_e4.hex_86.Thm_ssc_d1_described_child
-- name    : ssc_d1_described_child
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:07.704145+00:00
-- url     : https://prove2.me/theorems/e4860c61-0a01-5a1f-ae5e-63768f03a232
-- title:
--   Correct descriptors of numbered child graphs
-- statement:
--   Show that each generated directory contains valid vertex records and has the contraction requested by the parent.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_84.hex_eb.Def_SscBranchSelection
open Ssc Ssc.D1
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem ssc_d1_described_child {I : Input} {entry : Entry I} {d k a u Δ p : ℕ} (w : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) w).Monic) (dim : (wordPolynomial (R:=ℤ) w).natDegree=d+1)
    (coef : ∀i : Fin (d+1),(RingCode.bitVector (p:=p+1) w).get i=((wordPolynomial (R:=ℤ) w).coeff i.val:ZMod (2^(p+1))))
    (D : VisitGraph.Description I entry w mon k) (valid : D.graph.Valid Δ) (pass : (greedyPlan D.graph a Δ valid).Pass I.s u Δ)
    (sound : TowerFunction.Sound) (odd : PacketWeights.Integral a) (t : Grid a) (act : activeShift u t)
    (z : Fin (d+1)→Bool) (g : Fin 64) (xs : List ℕ)
    (edges : D.graph.edges≤I.edges) (tiles : (2^a)^1000≤I.s) (bits : p+1≤I.prec+64*I.edges*I.s) :
    let P := CheckedChild.placement D.graph valid pass
    let L := P.layout t act
    xs.length=(GlobalModeTape.labels (p':=p+1) L).size → (∀j∈xs,j<p+2) →
    ∃H : VisitGraph.Description I entry w mon k,
      NumberedChild.build (VisitGraph.directory D) (List.ofFn w) (DirectoryPlan.layout (VisitGraph.directory D) a)
        (ModeCursorTape.nums xs) D.graph.edges a t.val g.val (p+1) (k+1) (WordOrder.rank z)=VisitGraph.directory H ∧
      H.graph.value=(BranchSelection.lift P mon w (p+1) t act z g xs).value ∧ H.graph.Valid Δ ∧
      8*H.graph.edges≤D.graph.edges ∧ H.graph.left+H.graph.right≤D.graph.left+D.graph.right+Fintype.card (ChildGeometry.Group.Key (e:=D.graph.edges) (a:=a)) := by sorry
