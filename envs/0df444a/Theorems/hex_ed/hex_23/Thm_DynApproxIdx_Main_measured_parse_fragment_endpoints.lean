-- Prove2me | Theorems.hex_ed.hex_23.Thm_DynApproxIdx_Main_measured_parse_fragment_endpoints
-- name    : DynApproxIdx.Main.measured_parse_fragment_endpoints
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:49:04.942518+00:00
-- url     : https://prove2.me/theorems/ed232be9-f0b9-52b5-a266-e99470724b1c
-- title:
--   Retrieve canonical fragment cuts from an editable measured parse level
-- statement:
--   A parse sequence caches constant-size records for count, raw length, compressed parents and its edge runs. Two rank splits give either exact edge descriptor and the true next-level cut of a substring. The operation works on every balanced sequence state, including those created by splices, without an absolute-position table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, dynamic maintenance of context-insensitive fragments.

import Definitions.hex_32.hex_99.Def_DynApproxIdx_Main_MeasuredParseEndpoints

namespace DynApproxIdx.Main
open DynApproxIdx.Main.MeasuredParseEndpoints DynApproxIdx.Main.MeasuredSequence

theorem measured_parse_fragment_endpoints (op : FragmentPass) (t : Seq ParseSymbol Info) (sound : Sound (ops op) t) (i : ℕ) :
    let s := flatten t
    let l := left op t i
    let r := right op t i
    l=((clipFragmentEnd op false (s.drop i)).1,lookupLeftCut op s i) ∧
    r=((clipFragmentEnd op true (s.take i).reverse).1,lookupRightCut op s i) ∧
    (∀ a b, info op (a++b)=combine op (info op a) (info op b)) ∧
    get t=info op s ∧ get (divide (ops op) t i).1=info op (s.take i) ∧
    get (divide (ops op) t i).2=info op (s.drop i) ∧
    (∀ x, descriptor op false (info op x)=(clipFragmentEnd op false x).1 ∧
      descriptor op true (info op x)=(clipFragmentEnd op true x.reverse).1) := by sorry
end DynApproxIdx.Main
