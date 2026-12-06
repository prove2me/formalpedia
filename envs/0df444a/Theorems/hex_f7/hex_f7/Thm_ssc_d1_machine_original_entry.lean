-- Prove2me | Theorems.hex_f7.hex_f7.Thm_ssc_d1_machine_original_entry
-- name    : ssc_d1_machine_original_entry
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:48.087333+00:00
-- url     : https://prove2.me/theorems/f7f700bf-6c30-5566-8298-27abd1b6aa38
-- title:
--   Executing original vertex queries in a recursive call
-- statement:
--   A linked finite stack routine builds the entry query from the stored graph, invokes the given TM and returns its coefficient record. It preserves the other vertices and assignment in polynomial space.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_7c.hex_8d.Def_SscOriginalFetch

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_original_entry {q : ℕ} (M : Machine q) : ∃ D : ℕ,
    ∀ {n d k A b : ℕ} (I : Input) (entry : Entry I) (eval : Evaluates M A b I entry)
      (v : Vertex I) (port : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store 16) (B : ℕ),
    let size := I.s+(encode I).length+2
    let peak := 19*(B^D+B+1)+B^D+8*size^b+12
    2≤B → Fits s B → port.length=(ports I v).length →
    s 0=VertexRecord.withPorts port (OriginalFetch.tag I d k v)++tail →
    s 1=NativeStack.bodyBits (encode I) → s 11=List.ofFn x →
    ∃ (vtime steps : ℕ) (out : Store 16), (vtime:ℝ)≤(size:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
      steps≤B^D+4*vtime+7*size^b+13 ∧
      (OriginalFetch.routine M).Returns peak (ListRegisterProgram.wordStore s) steps
        (ListRegisterProgram.wordStore out) ∧
      out 0=tail ∧ out 1=s 1 ∧ out 11=s 11 ∧ out 3=record I (entry v (port.map x)) := by sorry
