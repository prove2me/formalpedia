-- Prove2me | Theorems.hex_e9.hex_75.Thm_ssc_d1_reachable_leaf_machine
-- name    : ssc_d1_reachable_leaf_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:14.300853+00:00
-- url     : https://prove2.me/theorems/e975e5cd-54b3-5e5a-a100-a446cf6fc2a2
-- title:
--   Uniform evaluation of reachable leaves
-- statement:
--   Every reachable leaf has a bounded serialized representation on which a uniform machine computes its exact block within the contraction time rate and polynomial space.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Definitions.hex_e1.hex_cb.Def_SscLeafMachine

open Ssc Ssc.D1 Ssc.D1.ReachableLeaf Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_reachable_leaf_machine {states} (M : Machine states) : ∃ D : ℕ,
    ∀ {d k A b vdeg C depth p : ℕ} (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry)
    (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic) (G : PortNetwork (integralTower (wordPolynomial w) (k+1))),
    Admissible C vdeg I → I.ell=k+1 →
    FiniteCall mon d k I.s (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) I.prec depth G (p+1) →
    G.edges≤leafThreshold I.s (Nat.clog 2 I.s) →
    ∃ refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k,
      (∀i,(refs i).write.length≤VertexRecord.bitBudget I.s I.edges I.prec d k (I.left+I.right) ∧
        (refs i).ValidAt (GraphRows.root k I entry w mon).arity I.s (I.prec+64*I.edges*I.s) (G.arity i) ∧
        ∀bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) ∧
      ∀ (tail : List Bool) (a : Store LeafInstall.Size) (B : ℕ),
        (I.s+(encode I).length+2)^b≤B → 2≤B → Fits a B →
        a (LeafInstall.outer 0)=G.frameBits refs++tail → a (LeafInstall.outer 30)=NativeStack.bodyBits (encode I) →
        a (LeafInstall.outer 8)=List.ofFn w → (a (LeafInstall.outer 9)).length=k+1 → (a (LeafInstall.outer 10)).length=p+1 →
        (a (LeafInstall.outer 11)).length=I.prec →
        ∃ (t : ℕ) (out : Store LeafInstall.Size),
          (t:ℝ)≤(B:ℝ)^D*(2:ℝ)^((rate C A:ℝ)*cspExponent I.s) ∧
          (LeafMachine.routine M).Returns (B^D) (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore out) ∧
          LeafMachine.Result a out tail ((TapeCodec.block d k (p+1)).write (leafBlock mon d k (p+1) (RingCode.bitVector w) G)) := by sorry
