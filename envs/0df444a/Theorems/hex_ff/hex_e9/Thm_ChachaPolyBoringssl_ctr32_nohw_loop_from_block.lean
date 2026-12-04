-- Prove2me | Theorems.hex_ff.hex_e9.Thm_ChachaPolyBoringssl_ctr32_nohw_loop_from_block
-- name    : ChachaPolyBoringssl.ctr32_nohw_loop_from_block
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:22:03.812274+00:00
-- url     : https://prove2.me/theorems/ffe98584-e105-501c-bc1e-711f1f9c7fea
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — ChaCha20_ctr32_nohw's outer loop entered at any block runs to the return
-- statement:
--   A step of the proof of `ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon`: the code from `.Loop_outer` of `ChaCha20_ctr32_nohw` (text offset 21912 of `ChachaPolyBoringssl.bsslAeadLib`, BoringSSL `crypto/chacha/asm/chacha-armv8.pl` at commit `18d1ab4f`) to the function's return, entered at block $j$. The 512-byte path of `ChaCha20_ctr32_neon` jumps here when fewer than 192 bytes remain. The definitions are those of the bundle `ChachaPolyBoringssl_NeonSteps`.
--
--   The statement is in continuation form. Fix the placement (`Placeable`), a CPU with floating point and Advanced SIMD, a running state $s_0$, a frame address $A$ with $A$ and $A - 64$ 16-byte aligned, a key, a nonce, a counter $ctr$, and an input $x$ with $|x| < 2^{64}$ read from address $X_1$ and written at $X_0$. The input may be in place (`ip`): then the bytes at $X_0 + k$ are the rest of the input. Otherwise the input bytes at $X_1 + k$ are readable whenever the output bytes and $G$ are owned. Fix packed registers $P$ such that, at every block $j$ with $64 j < |x|$, registers with `PkOk r P j` give `nhInit r = initState key (ctr + j) nonce`. Assume a continuation: every state at the return address `s x30`, with stack pointer $A + 96$, `x19`–`x30` equal to the saved $s$, the low halves of `v8`–`v15` as in $V$, and memory holding `chacha20Encrypt key ctr nonce x` at $X_0$, 64 bytes at $A - 64$, $G$, the saved cells `nhCells A s` and a frame $W_r$, reaches $Q$.
--
--   Then, for every block $j$ with $64 j < |x|$, the state at text 21912 reaches $Q$ when it has: `x0` $= X_0 + 64j$, `x1` $= X_1 + 64j$, `x2` $= |x| - 64j$, `PkOk r P j`, `x29` $= A$, stack pointer $A - 64$, the low halves of `v8`–`v15` as in $V$, the encryption of the first $64j$ bytes at $X_0$ followed by bytes $y$ with $|y| = |x| - 64j$ (the rest of the input when in place), the 64 bytes at $A - 64$, $G$, the saved cells and $W_r$, and the library's code loaded.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_nohw, the outer loop .Loop_outer and what follows it), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_a7.hex_65.Def_ChachaPolyBoringssl_NeonSteps

namespace ChachaPolyBoringssl

open Arm64 Arm64.Obj NeonSteps

theorem ctr32_nohw_loop_from_block {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    {s0 : State} {Q : State → Prop} (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (Pv : BitVec 5 → BitVec 64)
    (hinit : ∀ (r : BitVec 5 → BitVec 64) (j : Nat), 64 * j < x.length → PkOk r Pv j →
      nhInit r = initState key (ctr + BitVec.ofNat 32 j) nonce)
    (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (V : BitVec 5 → BitVec 128)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' V →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (bsslAeadLib.program pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q) :
    ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (y : List (BitVec 8)),
      64 * j < x.length →
      r 0#5 = X0 + BitVec.ofNat 64 (64 * j) → r 1#5 = X1 + BitVec.ofNat 64 (64 * j) →
      r 2#5 = BitVec.ofNat 64 (x.length - 64 * j) → PkOk r Pv j → r 29#5 = A →
      y.length = x.length - 64 * j → (ip = true → y = x.drop (64 * j)) → VKeep v V →
      (m ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗
        ((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ y) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      (bsslAeadLib.program pl ex).CodeLoaded m →
      Reach cpu (bsslAeadLib.program pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 21912) r (A - 64#64) ps m v) Q := by
  sorry

end ChachaPolyBoringssl
