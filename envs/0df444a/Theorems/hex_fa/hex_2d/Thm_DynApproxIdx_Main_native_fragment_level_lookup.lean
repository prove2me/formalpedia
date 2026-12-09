-- Prove2me | Theorems.hex_fa.hex_2d.Thm_DynApproxIdx_Main_native_fragment_level_lookup
-- name    : DynApproxIdx.Main.native_fragment_level_lookup
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:16:31.482802+00:00
-- url     : https://prove2.me/theorems/fa2d342b-a617-58ca-8714-38d6f9849367
-- title:
--   Native logarithmic-depth fragment-level lookup with an exact memory frame
-- statement:
--   For every native embedding, sufficiently wide words and every encoded pattern-layer table, the 17-instruction routine returns the actual intrinsic fragment level in at most 14h+4 RAM steps. At all intermediate times it preserves input, output, coin position, and every cell outside eight relocatable scratch registers. The result is a natural-number word without overflow.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 7, Lemma 7.14: evaluating a pattern fragment level for the balanced range decomposition on a word RAM. The exact instruction listing and intermediate-state execution bound are supplied here.

import Definitions.hex_4c.hex_13.Def_DynApproxIdx_Main_NativeFragmentLookup

namespace DynApproxIdx.Main

open DynBrooks

theorem native_fragment_level_lookup (R : Program) (reg entry done : ℕ)
    (block : ∀ i<17, R[entry+i]?=(fragmentLookupProgram reg entry done)[i]?)
    (w : ℕ) (ω : ℕ → BitVec w) (c : Config w) (s : List ParseSymbol) (ops : List FragmentPass)
    (l r stride base : ℕ) (lr : l≤r) (rs : r ≤ s.length) (stride_ok : s.length < stride)
    (one : 1<2^(w-1)) (word_stride : stride<2^(w-1)) (word_depth : ops.length<2^(w-1))
    (safe : reg+8≤base) (address : base+(stride+stride)*ops.length<2^w)
    (table : FragmentOracleStored c.mem stride base (makeFragmentOracleIndex s ops))
    (pc : c.pc=entry) (h0 : c.mem (reg+0)=BitVec.ofNat w l) (h1 : c.mem (reg+1)=BitVec.ofNat w r)
    (h2 : c.mem (reg+2)=BitVec.ofNat w stride) (h3 : c.mem (reg+3)=BitVec.ofNat w base)
    (h4 : c.mem (reg+4)=BitVec.ofNat w ops.length) :
    ∃ T≤14*ops.length+4, let d := run R ω c T
      d.pc=done ∧ (d.mem (reg+5)).toNat=fragmentLevel (layerSlice s l r) ops ∧
      (∀ t<T, ¬IsCompleted R (run R ω c t)) ∧ ∀ t≤T, let v := run R ω c t
        v.input=c.input ∧ v.output=c.output ∧ v.coinPos=c.coinPos ∧
        ∀ i, i < reg ∨ reg+8 ≤ i → v.mem i=c.mem i := by sorry

end DynApproxIdx.Main
