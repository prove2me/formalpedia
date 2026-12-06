-- Prove2me | Theorems.hex_fc.hex_58.Thm_ssc_d1_machine_leaf
-- name    : ssc_d1_machine_leaf
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:20.322796+00:00
-- url     : https://prove2.me/theorems/fc58ade1-0c1c-5ae4-8846-ce30bf2adde9
-- title:
--   Evaluate a serialized contraction leaf
-- statement:
--   A single finite instruction table parses a complete frame and computes its exact contraction with separate time and work-space bounds.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_e1.hex_cb.Def_SscLeafMachine

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_leaf {states} (M : Machine states) : ∃ D : ℕ,∀ {d k A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (p E : ℕ) (G : PortNetwork (integralTower (wordPolynomial w) (k+1))) (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k)
    (tail : List Bool) (s : Store LeafInstall.Size) (B : ℕ),
    (∀ i bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) →
    (∀r∈GraphRows.rows G refs,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B → 2≤B → Fits s B →
    s (LeafInstall.outer 0)=G.frameBits refs++tail → s (LeafInstall.outer 30)=NativeStack.bodyBits (encode I) →
    s (LeafInstall.outer 8)=List.ofFn w → (s (LeafInstall.outer 9)).length=k+1 → (s (LeafInstall.outer 10)).length=p+1 →
    (s (LeafInstall.outer 11)).length=I.prec →
    ∃ (t : ℕ) (out : Store LeafInstall.Size), t≤B^D*2^(E+G.edges) ∧
      (LeafMachine.routine M).Returns (B^D) (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      LeafMachine.Result s out tail ((TapeCodec.block d k (p+1)).write (leafBlock mon d k (p+1) (RingCode.bitVector w) G)) := by sorry
