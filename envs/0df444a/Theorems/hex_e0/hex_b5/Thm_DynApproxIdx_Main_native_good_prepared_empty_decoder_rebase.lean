-- Prove2me | Theorems.hex_e0.hex_b5.Thm_DynApproxIdx_Main_native_good_prepared_empty_decoder_rebase
-- name    : DynApproxIdx.Main.native_good_prepared_empty_decoder_rebase
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T04:52:59.227114+00:00
-- url     : https://prove2.me/theorems/e0b52dd3-fe3a-5bc0-ae16-39e3d360934a
-- title:
--   Rebase an empty level-zero decoder for an ingress symbol
-- statement:
--   For any persistent parse image whose level-zero dictionary is empty, adjoining a newly named symbol to the vocabulary admits a decoder and name-map update that maps the new identifier to that symbol and leaves every represented level string unchanged. No model or canonical-name hypothesis on the empty old level is required.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission, parse hierarchy initialization and update sections.

import Definitions.hex_1a.hex_e5.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase

import Definitions.hex_1a.hex_e5.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase
import Theorems.hex_75.hex_ed.Thm_DynApproxIdx_Main_native_good_prepared_decoder_rebase

namespace DynApproxIdx.Main
open NativeGoodPreparedEmptyDecoderRebase NativeGoodPreparedDecoderRebase
open NativeParseLevelsNoLetter NativeEditFringes DualPatchFringes

theorem native_good_prepared_empty_decoder_rebase :
    NativeGoodPreparedEmptyDecoderRebase.Spec := by
  intro ops arenas D H top U rows xs dones decs names state L' id char hImage hEmpty hprefix hnamed
  have hcanonical : ∀ x, x ∈ ([] : List ParseSymbol) → names 0 x = ([] : List ParseSymbol).idxOf x := by
    intro x hx
    simp at hx
  have hcovered : ∀ t, t ∈ xs 0 → ∀ q,
      NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → decs 0 q ∈ ([] : List ParseSymbol) := by
    intro t ht q hq
    rw [hEmpty] at ht
    simp at ht
  exact native_good_prepared_decoder_rebase ops arenas D H top U rows xs dones decs names state
    [] L' id char hImage (by simpa using hprefix) hcanonical hcovered hnamed

end DynApproxIdx.Main
