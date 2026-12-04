-- Prove2me | Theorems.hex_e1.hex_71.Thm_ChachaPolyBoringssl_ctr32_neon_path512
-- name    : ChachaPolyBoringssl.ctr32_neon_path512
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:21:43.59649+00:00
-- url     : https://prove2.me/theorems/e171e25d-e625-5cb5-a468-c98ea0307b13
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — ChaCha20_ctr32_neon's 512-byte path runs to the return
-- statement:
--   A step of the proof of `ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon`: the code from `.L512_or_more_neon` in `ChaCha20_512_neon` (text offset 24516 of `ChachaPolyBoringssl.bsslAeadLib`, BoringSSL `crypto/chacha/asm/chacha-armv8.pl` at commit `18d1ab4f`) to the return. `ChaCha20_ctr32_neon` branches there after its prologue when `in_len` $\ge 512$. The path encrypts 512 bytes per iteration. It continues with the leftovers in the 256-byte loop or in `ChaCha20_ctr32_nohw`'s outer loop, or returns. The definitions are those of the bundle `ChachaPolyBoringssl_NeonSteps`.
--
--   Fix the placement (`Placeable`), a CPU with floating point and Advanced SIMD, a running state $s_0$, and a frame address $A$ with $A$, $A - 64$ and $A - 192$ 16-byte aligned. Fix a 32-byte key, a 12-byte nonce, a counter $ctr$ and an input $x$ with $512 \le |x| < 2^{64}$ and $ctr + \lceil |x|/64 \rceil \le 2^{32}$. The input is read from $X_1$ and written at $X_0$, in place (`ip`) or with the input bytes readable as in `ChachaPolyBoringssl.ctr32_nohw_loop_from_block`. Assume a continuation: every state at the return address `s x30`, with stack pointer $A + 96$, `x19`–`x30` equal to the saved $s$, the low halves of `v8`–`v15` as at entry, and memory holding `chacha20Encrypt key ctr nonce x` at $X_0$, 128 bytes at $A - 192$, 64 bytes at $A - 64$, $G$, the saved cells `nhCells A s` and a frame $W_r$, reaches $Q$.
--
--   Then the state at text 24516 reaches $Q$ when it has: memory holding bytes $y$ at $X_0$ with $|y| = |x|$ (and $y = x$ when in place), 128 bytes at $A - 192$, 64 bytes at $A - 64$, $G$, the saved cells and $W_r$; readable at $S$ the library's constant block `bsslAeadPlacedData14` (sigma, `.Lone`, the rotation table), at $K$ the key, and at $C$ the counter (4 bytes little-endian) followed by the nonce; `x0` $= X_0$, `x1` $= X_1$, `x2` $= |x|$, `x3` $= K$, `x4` $= C$, `x5` $= S$, `x29` $= A$, stack pointer $A$; and the library's code loaded.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_512_neon from .L512_or_more_neon to the return), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_a7.hex_65.Def_ChachaPolyBoringssl_NeonSteps

namespace ChachaPolyBoringssl

open Arm64 Arm64.Obj NeonSteps

theorem ctr32_neon_path512 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    {s0 : State} {Q : State → Prop} (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (hB : ((A - 192#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (h512 : 512 ≤ x.length) (hctr : ctr.toNat + (x.length + 63) / 64 ≤ 2 ^ 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12)
    (S K C : BitVec 64) (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (y : List (BitVec 8)) (hyl : y.length = x.length) (hyi : ip = true → y = x)
    (hm : m ⊨ (X0 ↦ₛ y) ∗ memRegion (A - 192#64) 128 ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr))
    (hS : Readable m S bsslAeadPlacedData14) (hK : Readable m K key)
    (hC : Readable m C (ChachaPolyBoringsslV2.leN 4 ctr.toNat ++ nonce))
    (r0 : r 0#5 = X0) (r1 : r 1#5 = X1) (r2 : r 2#5 = BitVec.ofNat 64 x.length)
    (r3 : r 3#5 = K) (r4 : r 4#5 = C) (r5 : r 5#5 = S) (r29 : r 29#5 = A)
    (hCL : (bsslAeadLib.program pl ex).CodeLoaded m)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' v →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 192#64) 128 ∗
        memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (bsslAeadLib.program pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q) :
    Reach cpu (bsslAeadLib.program pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 24516) r A ps m v) Q := by
  sorry

end ChachaPolyBoringssl
