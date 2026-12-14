-- Prove2me | Theorems.hex_ea.hex_ed.Thm_SimpleOmega94_compression_step2_gadgets
-- name    : SimpleOmega94.compression_step2_gadgets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T20:36:37.150617+00:00
-- url     : https://prove2.me/theorems/eaed1c4f-68d6-5c57-a335-c5d5bbf69665
-- title:
--   Step-2 Trivalent Routing, Matching, Adaptive Selection, and Run-Expansion Gadgets
-- statement:
--   Let $p$ be a prime and assume the wide-routing volume bound `hWide` over $\mathbb{F}_p$: for every $\zeta > 0$ there exist $a \ge 2$ and $C > 0$ such that $\mathrm{netVol}_{\mathbb{F}_p}(\mathrm{tagFun}_{\mathbb{F}_p}(h, w)) \le C \cdot 2^h w h^\zeta$ for all $h \ge 1$ and $w \ge h^a$.
--
--   Then there exists an exponent $\kappa \in (0, 1)$ such that over **every** field $K$ admitting a ring homomorphism $\mathbb{F}_p \to K$, the following four families of trivalent routing, matching, selection, and buffer-expansion indicators obey near-linear volume bounds:
--
--   1. **Base-changed subquadratic sorting and arbitrary-width permutation routing (`sortFun`, `permRouteFun`):**
--      - For every $c \ge 1$, there exists $C_s > 0$ such that for all $h \ge 1$ and $l_{\mathrm{key}} + v \le c h$,
--        $$
--        \mathrm{netVol}_K\bigl(\mathrm{sortFun}_K(h, l_{\mathrm{key}}, v)\bigr) \;\le\; C_s \, 2^h \, h^{1 + \kappa}.
--        $$
--      - There exists $C_{\mathrm{pr}} > 0$ such that for all $h, W_{\mathrm{pay}} \ge 1$, the indicator `permRouteFun` enforcing that `tag : Fin (2^h) → Fin (2^h)` is a bijection routing $W_{\mathrm{pay}}$-bit payloads (`dstPay (tag i) = srcPay i`) satisfies
--        $$
--        \mathrm{netVol}_K(\mathrm{permRouteFun}) \;\le\; C_{\mathrm{pr}} \, 2^h (W_{\mathrm{pay}} + h) \, h^\kappa.
--        $$
--   2. **One-to-one keyed active-record matching (`matchPairsFun`):** For every $c \ge 1$, there exists $C_{\mathrm{mp}} > 0$ such that for $N_A$ left and $N_B$ right `(act, key, val)` records with $h := \max(1, \lceil \log_2(N_A + N_B) \rceil)$ and $l_{\mathrm{key}} + v + 2 \le c h$, the indicator enforcing distinct keys among active left/right records and a $1$-to-$1$ matching on `(key, val)` obeys $\mathrm{netVol}_K(\mathrm{matchPairsFun}) \le C_{\mathrm{mp}} \, 2^h h^{1 + \kappa}$.
--   3. **Two-level adaptive first-good selector (`twoLevelFirstGoodFun`):** Under non-overflow bit-width bounds, the indicator selecting the lexicographically first candidate $c^* < C_{\mathrm{cand}}$ with $\sum_{v, g} \mathrm{contrib}(c^*, v, g) \le \mathrm{bound}$ obeys
--      $$
--      \mathrm{netVol}_K(\mathrm{twoLevelFirstGoodFun}) \;\le\; C_{\mathrm{fg}} \Bigl(C_{\mathrm{cand}}\bigl(H G_{\mathrm{blk}} (B_{\mathrm{blk}} + 1) + H (B_{\mathrm{glob}} + 1)\bigr) + (C_{\mathrm{cand}} + 1)(L_c + 1) + B_{\mathrm{glob}} + 1\Bigr).
--      $$
--   4. **Prefix-occupancy / strictly-increasing owner check (`prefixIncFun`) and contiguous run-length buffer expansion (`runExpandFun`):**
--      - `prefixIncFun` on $N_t$ slots of $B_{\mathrm{own}}$-bit owner IDs has trivalent volume $\le C_{\mathrm{pi}}(N_t + 1)(B_{\mathrm{own}} + 1)$.
--      - `runExpandFun` expanding $R$ contiguous runs `(len, tag)` onto a buffer of $T_{\mathrm{buf}} < 2^{B_{\mathrm{pos}}}$ positions `(act, tagOut, offOut)` (zero-pinned beyond $\sum \mathrm{len}$) obeys $\mathrm{netVol}_K(\mathrm{runExpandFun}) \le C_{\mathrm{re}} \, 2^h h^{1 + \kappa}$ whenever $2 B_{\mathrm{pos}} + W_{\mathrm{tag}} + 2 \le c h$ with $h := \max(1, \lceil \log_2(R + T_{\mathrm{buf}} + 1) \rceil)$.
--
--   These gadgets supply the exact low-overhead trivalent primitives needed for Step 2 of Proposition 7.6 (`network_compression`) over finite extensions $k_1 / \mathbb{F}_p$.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step-2 Trivalent Routing, Matching, Adaptive Selection, and Run-Expansion Gadgets
(`compression_step2_gadgets`):**
Assuming wide routing `hWide` over `ZMod p`, there exists `κ ∈ (0, 1)` such that over EVERY
field `K` admitting a ring homomorphism `ZMod p →+* K`:
1. **Base-changed subquadratic sorting and arbitrary-width permutation routing (`permRouteFun`):**
   - For every `c ≥ 1`, `sortFun K h lkey v` (`lkey + v ≤ c * h`) has trivalent volume
     `O_c(2^h * h^(1 + κ))`.
   - For every `h ≥ 1` and `W_pay ≥ 1`, routing `2^h` payloads of width `W_pay` along a bijection
     `tag : Fin (2^h) → Fin (2^h)` has trivalent volume `O(2^h * (W_pay + h) * h^κ)`.
2. **1-to-1 keyed active-record matching (`matchPairsFun`):**
   For `N_A` left and `N_B` right `(act, key, val)` records (`h = max 1 (Nat.clog 2 (N_A + N_B))`,
   `lkey + v + 2 ≤ c * h`), enforcing strict key distinctness on active left/right records and
   1-to-1 key/value matching between active left and active right records has trivalent volume
   `O_c(2^h * h^(1 + κ))`.
3. **Two-level adaptive lexicographically-first-good selector (`twoLevelFirstGoodFun`):**
   Enforcing that `c* : Fin L_c → Bool` is the lexicographically first candidate `c : Fin C_cand`
   with `∑ v : Fin H, ∑ g : Fin G_blk, contrib v g c ≤ bound` (under non-overflow bounds) has
   trivalent volume `O(C_cand * (H * G_blk * (B_blk + 1) + H * (B_glob + 1)) + (C_cand + 1) * (L_c + 1))`.
4. **Prefix-occupancy & strictly-increasing owner check (`prefixIncFun`) and contiguous
   run-length buffer expansion (`runExpandFun`):**
   - `prefixIncFun` on `N_t` slots with `B_own`-bit owner IDs has trivalent volume
     `O((N_t + 1) * (B_own + 1))`.
   - `runExpandFun` expands `R` contiguous runs `(len, tag)` onto `T_buf` buffer positions
     `(act, tagOut, offOut)` (zero-pinned beyond total length) in trivalent volume
     `O_c(2^h * h^(1 + κ))` whenever `2 * B_pos + W_tag + 2 ≤ c * h` (`h = max 1 (Nat.clog 2 (R + T_buf + 1))`). -/
theorem compression_step2_gadgets
    (p : ℕ) [Fact (Nat.Prime p)]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
            C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      -- =======================================================================
      -- PART 1: Base-changed `sortFun` + arbitrary-width `permRouteFun`
      -- =======================================================================
      ((∀ c : ℕ, 1 ≤ c →
          ∃ C_s : ℝ, 0 < C_s ∧
            ∀ (K : Type) [Field K], (ZMod p →+* K) →
              ∀ h lkey v : ℕ, 1 ≤ h → lkey + v ≤ c * h →
                (netVol K (sortFun K h lkey v) : ℝ) ≤
                  C_s * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
       (∃ C_pr : ℝ, 0 < C_pr ∧
          ∀ (K : Type) [Field K], (ZMod p →+* K) →
            ∀ h W_pay : ℕ, 1 ≤ h → 1 ≤ W_pay →
              let permRouteFun : (Fin (2 ^ h * (h + 2 * W_pay)) → Bool) → K := fun input =>
                let tag (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
                  ⟨bitsToNat (fun b : Fin h => input (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
                    bitsToNat_lt _⟩
                let srcPay (i : Fin (2 ^ h)) (b : Fin W_pay) : Bool :=
                  input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))
                let dstPay (j : Fin (2 ^ h)) (b : Fin W_pay) : Bool :=
                  input (finProdFinEquiv (j, ⟨h + W_pay + b.1, by omega⟩))
                if Function.Bijective tag ∧ ∀ i : Fin (2 ^ h), dstPay (tag i) = srcPay i
                then 1 else 0
              (netVol K permRouteFun : ℝ) ≤
                C_pr * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) * (h : ℝ) ^ κ)) ∧
      -- =======================================================================
      -- PART 2: 1-to-1 keyed active-record matching (`matchPairsFun`)
      -- =======================================================================
      (∀ c : ℕ, 1 ≤ c →
        ∃ C_mp : ℝ, 0 < C_mp ∧
          ∀ (K : Type) [Field K], (ZMod p →+* K) →
            ∀ (N_A N_B lkey v : ℕ),
              let h : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
              lkey + v + 2 ≤ c * h →
              let recW : ℕ := 1 + lkey + v
              let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
                let actA (i : Fin N_A) : Bool :=
                  input ⟨i.1 * recW, by
                    have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let keyA (i : Fin N_A) : ℕ :=
                  bitsToNat fun b : Fin lkey =>
                    input ⟨i.1 * recW + 1 + b.1, by
                      have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                        Nat.mul_le_mul_right recW (by omega)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let valA (i : Fin N_A) (b : Fin v) : Bool :=
                  input ⟨i.1 * recW + 1 + lkey + b.1, by
                    have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let actB (j : Fin N_B) : Bool :=
                  input ⟨(N_A + j.1) * recW, by
                    have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let keyB (j : Fin N_B) : ℕ :=
                  bitsToNat fun b : Fin lkey =>
                    input ⟨(N_A + j.1) * recW + 1 + b.1, by
                      have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                        Nat.mul_le_mul_right recW (by omega)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let valB (j : Fin N_B) (b : Fin v) : Bool :=
                  input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
                    have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
                   (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
                   (∀ i : Fin N_A, actA i = true →
                     ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
                   (∀ j : Fin N_B, actB j = true →
                     ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
                then 1 else 0
              (netVol K matchPairsFun : ℝ) ≤
                C_mp * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
      -- =======================================================================
      -- PART 3: Two-level adaptive first-good selector (`twoLevelFirstGoodFun`)
      -- =======================================================================
      (∃ C_fg : ℕ, 1 ≤ C_fg ∧
        ∀ (K : Type) [Field K] (H G_blk C_cand B_leaf B_blk B_glob L_c : ℕ),
          B_leaf ≤ B_blk → B_blk ≤ B_glob →
          G_blk * (2 ^ B_leaf - 1) < 2 ^ B_blk →
          H * (G_blk * (2 ^ B_leaf - 1)) < 2 ^ B_glob →
          let totIn : ℕ := C_cand * H * G_blk * B_leaf + B_glob + L_c
          let twoLevelFirstGoodFun : (Fin totIn → Bool) → K := fun input =>
            let contrib (c : Fin C_cand) (v : Fin H) (g : Fin G_blk) : ℕ :=
              bitsToNat fun b : Fin B_leaf =>
                input ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
                  have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                    have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                    rw [Nat.add_mul, one_mul] at this; omega
                  have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
                    have := Nat.mul_le_mul_right G_blk h1
                    rw [Nat.add_mul, one_mul] at this; omega
                  have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                      C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                  rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
            let bound : ℕ :=
              bitsToNat fun b : Fin B_glob =>
                input ⟨C_cand * H * G_blk * B_leaf + b.1, by dsimp only [totIn]; omega⟩
            let idx : ℕ :=
              bitsToNat fun b : Fin L_c =>
                input ⟨C_cand * H * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩
            let isGood (c : Fin C_cand) : Prop :=
              (∑ v : Fin H, ∑ g : Fin G_blk, contrib c v g) ≤ bound
            if hlt : idx < C_cand then
              if isGood ⟨idx, hlt⟩ ∧ ∀ c' : Fin C_cand, c'.1 < idx → ¬ isGood c' then 1 else 0
            else 0
          netVol K twoLevelFirstGoodFun ≤
            C_fg * (C_cand * (H * G_blk * (B_blk + 1) + H * (B_glob + 1)) +
              (C_cand + 1) * (L_c + 1) + B_glob + 1)) ∧
      -- =======================================================================
      -- PART 4: Prefix-occupancy + strictly-increasing owner (`prefixIncFun`)
      --         and contiguous run-length buffer expansion (`runExpandFun`)
      -- =======================================================================
      ((∃ C_pi : ℕ, 1 ≤ C_pi ∧
          ∀ (K : Type) [Field K] (N_t B_own : ℕ),
            let slotW : ℕ := 1 + B_own
            let prefixIncFun : (Fin (N_t * slotW) → Bool) → K := fun input =>
              let act (i : Fin N_t) : Bool :=
                input ⟨i.1 * slotW, by
                  have h1 : (i.1 + 1) * slotW ≤ N_t * slotW :=
                    Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
              let owner (i : Fin N_t) : ℕ :=
                bitsToNat fun b : Fin B_own =>
                  input ⟨i.1 * slotW + 1 + b.1, by
                    have h1 : (i.1 + 1) * slotW ≤ N_t * slotW :=
                      Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
              if ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
                  act ⟨i.1 + 1, hi⟩ = true →
                    act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
              then 1 else 0
            netVol K prefixIncFun ≤ C_pi * (N_t + 1) * (B_own + 1)) ∧
       (∀ c : ℕ, 1 ≤ c →
          ∃ C_re : ℝ, 0 < C_re ∧
            ∀ (K : Type) [Field K], (ZMod p →+* K) →
              ∀ (R T_buf B_pos W_tag : ℕ),
                T_buf < 2 ^ B_pos →
                let h : ℕ := max 1 (Nat.clog 2 (R + T_buf + 1))
                2 * B_pos + W_tag + 2 ≤ c * h →
                let runW : ℕ := B_pos + W_tag
                let bufW : ℕ := 1 + W_tag + B_pos
                let totW : ℕ := R * runW + T_buf * bufW
                let runExpandFun : (Fin totW → Bool) → K := fun input =>
                  let len (x : Fin R) : ℕ :=
                    bitsToNat fun b : Fin B_pos =>
                      input ⟨x.1 * runW + b.1, by
                        have h1 : (x.1 + 1) * runW ≤ R * runW :=
                          Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
                        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
                  let tag (x : Fin R) (b : Fin W_tag) : Bool :=
                    input ⟨x.1 * runW + B_pos + b.1, by
                      have h1 : (x.1 + 1) * runW ≤ R * runW :=
                        Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
                  let act (pos : Fin T_buf) : Bool :=
                    input ⟨R * runW + pos.1 * bufW, by
                      have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                        Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
                  let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
                    input ⟨R * runW + pos.1 * bufW + 1 + b.1, by
                      have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                        Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
                  let offOut (pos : Fin T_buf) : ℕ :=
                    bitsToNat fun b : Fin B_pos =>
                      input ⟨R * runW + pos.1 * bufW + 1 + W_tag + b.1, by
                        have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                          Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
                        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
                  let prefSum (x : Fin R) : ℕ :=
                    ∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < x.1), len x'
                  let totLen : ℕ := ∑ x : Fin R, len x
                  if totLen ≤ T_buf ∧
                     (∀ pos : Fin T_buf,
                       if hlt : pos.1 < totLen then
                         act pos = true ∧
                         ∃ x : Fin R, prefSum x ≤ pos.1 ∧ pos.1 < prefSum x + len x ∧
                           tagOut pos = tag x ∧ offOut pos = pos.1 - prefSum x
                       else
                         act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧
                           offOut pos = 0)
                  then 1 else 0
                (netVol K runExpandFun : ℝ) ≤
                  C_re * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))) := by
  sorry

end SimpleOmega94
