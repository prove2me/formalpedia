-- Prove2me | Theorems.hex_e0.hex_5c.Thm_AeadNoLeaksBoringssl_kopen_ML_loop
-- name    : AeadNoLeaksBoringssl.kopen_ML_loop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:35.16402+00:00
-- url     : https://prove2.me/theorems/e05c6935-4977-5d1b-af5a-c5d74adf87b2
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the rounds of the main loop
-- statement:
--   The interleaved ChaCha20 rounds and Poly1305 blocks of the main loop: every continuation reached from the loop exit is reached.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_ML_loop (c : Ctx) (hc : Hyp c) {k H : Nat} (hk16 : k % 16 = 0) {Q : State → Prop}
--       (KX : ∀ s', XInv c k H s' → Reach c.cpu c.p s' Q) :
--       ∀ n : Nat, ∀ d h e6 e7 s, Bod e6 e7 ≤ n → AInv c k d h e6 e7 s → AAr c k H d h e6 e7 →
--         Reach c.cpu c.p s Q
--   ```
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_open

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open AeadNoLeaksK10O AeadNoLeaksK10O.ML
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kopen_ML_loop (c : Ctx) (hc : Hyp c) {k H : Nat} (hk16 : k % 16 = 0) {Q : State → Prop}
    (KX : ∀ s', XInv c k H s' → Reach c.cpu c.p s' Q) :
    ∀ n : Nat, ∀ d h e6 e7 s, Bod e6 e7 ≤ n → AInv c k d h e6 e7 s → AAr c k H d h e6 e7 →
      Reach c.cpu c.p s Q := by
  sorry
