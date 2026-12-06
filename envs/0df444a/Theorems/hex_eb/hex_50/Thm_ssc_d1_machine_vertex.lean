-- Prove2me | Theorems.hex_eb.hex_50.Thm_ssc_d1_machine_vertex
-- name    : ssc_d1_machine_vertex
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:54.298178+00:00
-- url     : https://prove2.me/theorems/eb505d8f-3422-57c4-be0f-112c3aeca498
-- title:
--   Evaluate either kind of vertex from the tape
-- statement:
--   The compiled tag dispatcher returns the exact transferred coefficient and clears private registers on every successful return.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_db.hex_8f.Def_SscVertexContracts

open Ssc Ssc.D1 Ssc.D1.VertexCall Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

theorem ssc_d1_machine_vertex {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (tag : VertexRecord I.left I.right d k) (ps : List (Fin n)) (x : Fin n→Bool) (tail : List Bool) (s : Store VertexCall.Size) (B : ℕ),
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → InputWords I w x k q s → WellFormed I ps.length tag → s (arg 0)=tag.withPorts ps++tail →
    Runs (VertexCall.routine M) (B^D) (B^D*2^(exponent W tag)) s tail (encodedValue I entry w mon q tag (ps.map x)) := by sorry
