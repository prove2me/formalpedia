-- Prove2me | Theorems.hex_f3.hex_9b.Thm_AeadNoLeaksBoringssl_kseal_ML_pass_end
-- name    : AeadNoLeaksBoringssl.kseal_ML_pass_end
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:31.477863+00:00
-- url     : https://prove2.me/theorems/f39bfcb3-8fee-558c-96b1-73dd3f11281d
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_seal — the end of a pass of the main loop
-- statement:
--   The last part of a pass of the main loop: from the state after the rounds, the run reaches the return, by the next pass or the tail loop.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_seal`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KsealCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kseal_ML_pass_end (c : Ctx) (hc : Hyp c) (ht : KTail c) {k : Nat} (hk64 : k % 64 = 0) (hkl : k < c.n) (hk256 : 256 ≤ k)
--       (ih : k + 320 < c.n → ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
--       (s : State) (hx : XInv c k s) : Reach c.cpu c.p s c.Q
--   ```
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_seal

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open AeadNoLeaksK9S AeadNoLeaksK9S.ML
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kseal_ML_pass_end (c : Ctx) (hc : Hyp c) (ht : KTail c) {k : Nat} (hk64 : k % 64 = 0) (hkl : k < c.n) (hk256 : 256 ≤ k)
    (ih : k + 320 < c.n → ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
    (s : State) (hx : XInv c k s) : Reach c.cpu c.p s c.Q := by
  sorry
