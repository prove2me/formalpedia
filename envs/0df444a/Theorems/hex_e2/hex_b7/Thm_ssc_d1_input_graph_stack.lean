-- Prove2me | Theorems.hex_e2.hex_b7.Thm_ssc_d1_input_graph_stack
-- name    : ssc_d1_input_graph_stack
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:07.66599+00:00
-- url     : https://prove2.me/theorems/e2b7ee10-7dc1-5b2b-a12a-833107b29dc3
-- title:
--   Polynomial graph-stack storage on the original contraction input
-- statement:
--   With the binary modulus selected on the original input, every graph and vertex on an active recursion stack has a faithful record. The concatenated graph frames fit within a fixed polynomial in the original input size, uniformly over stacks and entry functions.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, polynomial-space graph stack on original inputs. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

theorem ssc_d1_input_graph_stack (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) (admissible : Ssc.D1.Admissible C b I) :
    ∃ (d k : ℕ) (w : Fin (d+1)→Bool) (mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic) (len : I.ell=k+1),
      Ssc.D1.selectModulus (d+1)=some w ∧ d+1=Ssc.D1.extensionDegree C I.s ∧
      let low := fun v=>Ssc.D1.RingCode.bitVector (p:=v) w
      let root : Ssc.D1.PortNetwork (Ssc.D1.integralTower (Ssc.D1.wordPolynomial (R:=ℤ) w) (k+1)) := len ▸ Ssc.D1.rootNetwork I entry mon
      ∀ depth (graphs : Fin (depth+1)→Ssc.D1.PortNetwork (Ssc.D1.integralTower (Ssc.D1.wordPolynomial (R:=ℤ) w) (k+1)))
        (precision : Fin (depth+1)→ℕ),
        (∀ i, Ssc.D1.FiniteCall mon d k I.s low root I.prec i.val (graphs i) (precision i)) →
        ∃ refs : ∀ i : Fin (depth+1), Fin (graphs i).left ⊕ Fin (graphs i).right → Ssc.D1.VertexRecord root.left root.right d k,
          (∀ i j args, (refs i j).value mon low root args=(graphs i).entryOf j args) ∧
          ((List.finRange (depth+1)).flatMap (fun i => (graphs i).frameBits (refs i))).length ≤
            (I.s+(Ssc.D1.encode I).length+2)^(100*C+500) := by sorry
