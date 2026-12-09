-- Prove2me | Theorems.hex_ee.hex_4b.Thm_DynApproxIdx_Main_native_measured_anchor_allocation
-- name    : DynApproxIdx.Main.native_measured_anchor_allocation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:51:01.770943+00:00
-- url     : https://prove2.me/theorems/ee4b8d01-05c3-5565-9107-f7422f26db62
-- title:
--   Nine native stores construct and preserve a measured anchor record
-- statement:
--   The two bounded RAM commands build a fresh leaf or a fork from its two persistent children. Every previously allocated measured tree remains available after either command, with the three cached measures and payload fields checked.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_measured_anchor_allocation (R top : ℕ) (s : NatState) :
    (∀ (t : Tree) (p : ℕ),placed R top s.mem p t → top ≤ R → stored R s.mem p t) ∧
    (∀ (t : Tree) (p next : ℕ) (m : ℕ→ℕ),placed R top s.mem p t → top ≤ next →
      (∀ i,128 ≤ i → i<top → m i=s.mem i) → placed R next m p t) ∧
    (∀ (x : Payload),128 ≤ top → top+9<R → s.mem 6=top → s.mem 7=x.letters → s.mem 8=x.live →
      s.mem 9=x.first → s.mem 10=x.second → x.letters<R → x.live<R → x.first<R → x.second<R → Built R top leafCmd s (.leaf x)) ∧
    (∀ (a b : Tree) (l r : ℕ),top+9<R → s.mem 6=top → s.mem 7=l → s.mem 8=r →
      placed R top s.mem l a → placed R top s.mem r b → (∀ axis,weight axis a+weight axis b<R) → Built R top forkCmd s (.fork a b)) ∧
    leafCmd.room ∧ forkCmd.room := by sorry

end DynApproxIdx.Main
