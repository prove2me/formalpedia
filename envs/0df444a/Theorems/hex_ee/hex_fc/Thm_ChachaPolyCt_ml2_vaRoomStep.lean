-- Prove2me | Theorems.hex_ee.hex_fc.Thm_ChachaPolyCt_ml2_vaRoomStep
-- name    : ChachaPolyCt.ml2_vaRoomStep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:09:14.31765+00:00
-- url     : https://prove2.me/theorems/eefc1acc-57b8-5474-a8bb-d9c9d81a8db4
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — address-space room is used up one mapping at a time
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v3` and `ChachaPolyCt.minv_libcFreeOk_nested_v3` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2`.
--
--   Room is used up one mapping at a time: after at most `j` new ranges of at most `B` bytes, room for `k + j` mappings leaves room for `k`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), address-space room is used up one mapping at a time (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

open ChachaPolyCt

theorem ChachaPolyCt.ml2_vaRoomStep :
    ∀ (m₀ m : Arm64.Memory) (k j B : Nat), VaRoom m₀ (k + j) B → MapGrowth m₀ m j B →
      VaRoom m k B := by
  sorry
