-- Prove2me | Theorems.hex_f2.hex_fe.Thm_ChachaPolyCt_ml2_vaRoom
-- name    : ChachaPolyCt.ml2_vaRoom
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:09:13.474257+00:00
-- url     : https://prove2.me/theorems/f2feb586-8ce8-5314-9111-f82b8411169b
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — address space left at a malloc entry
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v3` and `ChachaPolyCt.minv_libcFreeOk_nested_v3` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2`.
--
--   Address space at a `malloc` entry: the start's intervals and the allocator's regions (top groups charged to their live blocks or the 48 retained, reservations bounded through `AvailInReserve` and `StateInv`'s doubling bound, the program-break area) leave, by `HeapVaFits`, room for two more mappings of a length `B` that covers a group, the next `meta_area` reservation and an individually mapped block of up to `R` bytes.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the address space left at a malloc entry (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

open ChachaPolyCt

theorem ChachaPolyCt.ml2_vaRoom :
    ∀ (env : HeapEnv) (L : Live) (R b n t : Nat) (st : Mng.MallocngState)
      (rs : List (BitVec 64 × Nat)) (s : Arm64.State),
      Mng.StateInv st → MExtraInv st → MAbs st L → MSep env st rs → AvailInReserve st rs →
      MetaAccounted st → MAcct L R b n t st rs s → 2 ≤ n →
      ∃ B, 1081344 ≤ B ∧ nextReserveBytes st ≤ B ∧ Arm64.pageAlignUp (R + 20) ≤ B ∧
        VaRoom s.mem 2 B := by
  sorry
