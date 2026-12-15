-- Prove2me | Theorems.hex_f6.hex_33.Thm_SimpleOmega94_compression_local_grid_verify
-- name    : SimpleOmega94.compression_local_grid_verify
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T05:18:05.470597+00:00
-- url     : https://prove2.me/theorems/f633fc3a-5f24-5a7e-b6f7-d465215308b6
-- title:
--   Generic L-Layer Dynamic-Graph XOR-Shifted Local Witness-Grid Verifier
-- statement:
--   We establish a reusable trivalent tensor-network compiler for generic $L$-layer dynamic-graph XOR-shifted local witness-grid verification protocols used across Step 2 of Proposition 7.6 (network compression):
--
--   There exists a universal constant $C_{\mathrm{lgv}} \ge 1$ such that given a base field $k$ satisfying the wide-routing volume bound for $\mathrm{Tag}(h, w)$ (yielding batched-lookup constants $\kappa \in (0, 1)$ and $C_{\mathrm{lk}} > 0$), any extension field $K / k$, and an active-bijection router with parameters $(a, C_{\mathrm{rt}}, \zeta)$, for every grid dimension $(H, \mu, L, D_{\mathrm{nbr}}, W_{\mathrm{in}}, W_{\mathrm{wit}}, W_{\mathrm{st}}, W_{\mathrm{out}}, w_{\mathrm{chk}}, B_e, B_c)$ with $L \ge 1$, $w_{\mathrm{chk}} \ge 1$, $K_{\mathrm{chk}} = \max(1, \lceil 2^\mu W_{\mathrm{st}} / w_{\mathrm{chk}} \rceil) \le 2^{B_c}$, and $h_{\mathrm{st}}^a \le B_e + B_c + w_{\mathrm{chk}} + 1$:
--
--   1. **General $L$-layer local witness-grid verifier (`witnessGridVerifyNet`):** For **arbitrary** boolean local transition checkers $(\mathrm{checkInit}, \mathrm{checkStep}, \mathrm{checkOut})$ (requiring zero circuit-size bounds), there exists a trivalent tensor network $N$ over $K$ on the dynamic topology description $(\mathrm{actOut}, \mathrm{eidOut}, \mathrm{actIn}, \mathrm{eidIn}, \mathrm{shiftIn})$ and boundary arrays $(\mathrm{inArr}, \mathrm{outArr})$ such that whenever the active outgoing and incoming edge IDs are injective, $N(x)$ vanishes unless the active channels match bijectively, and on every valid topology $N(x)$ computes the exact count (in $K$) of witness-and-state grids $(\omega, \mathrm{st})$ satisfying $\mathrm{checkInit}$ at layer $0$, $\mathrm{checkStep}(\ell)$ at every layer $\ell \in \mathrm{Fin}\,L$ (with neighbor channel $d$ receiving $\mathrm{st}(\ell, h_{\mathrm{src}}, z \oplus \mathrm{shiftIn}(h, d))$ when active and $0$ otherwise), and $\mathrm{checkOut}$ at layer $L$, with total size
--      $$\mathrm{size}(N) \le C_{\mathrm{lgv}}\Bigl(C_{\mathrm{lk}}\bigl((M_{\mathrm{tot}} + 2^{u_{\mathrm{init}}})(1+u_{\mathrm{init}})^{1+\kappa} + L(M_{\mathrm{tot}} + 2^{u_{\mathrm{step}}})(1+u_{\mathrm{step}})^{1+\kappa} + (M_{\mathrm{tot}} + 2^{u_{\mathrm{out}}})(1+u_{\mathrm{out}})^{1+\kappa}\bigr)$$
--      $$+ O\bigl(M_{\mathrm{tot}}(u_{\mathrm{init}} + L u_{\mathrm{step}} + u_{\mathrm{out}}) + 2^{u_{\mathrm{init}}} u_{\mathrm{init}} + L 2^{u_{\mathrm{step}}} u_{\mathrm{step}} + 2^{u_{\mathrm{out}}} u_{\mathrm{out}} + L H D_{\mathrm{nbr}} 2^\mu (\mu + 1) W_{\mathrm{st}} + \mathrm{routeCost}\bigr)\Bigr).$$
--
--   2. **Deterministic-propagation specialization (`detGridVerifyNet`):** Given deterministic local update functions $(\mathrm{initFn}, \mathrm{stepFn}, \mathrm{validFn}, \mathrm{outFn})$, the internal state trajectory $\mathrm{st}$ collapses uniquely so that $N(x)$ evaluates the exact sum over per-cell witnesses $\omega$ whose resulting final state satisfies both $\mathrm{validFn}$ and $\mathrm{outFn}(\mathrm{st}_L) = \mathrm{outArr}$ at every cell $(h, z)$, with the same trivalent volume bound.
--
--   This theorem unifies the verification of both `local_arity_concentration` multi-round local rules and `halving_beat_local` subround/reset witness grids inside Proposition 7.6.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Generic `L`-layer dynamic-graph XOR-shifted local witness-grid verifier
(`compression_local_grid_verify`):**
Combines `compression_batched_verify` Parts 1–3 (`batchTableNet`, `xorButterflyNet`,
`fixedEdgeRouteNet`) into a reusable trivalent compiler for any `L`-layer local verification
protocol over `H` positions, `2^μ` blocks, and up to `D_nbr` dynamic XOR-shifted inter-position
message channels per position:
1. **Part 1 (`witnessGridVerifyNet`):** For arbitrary boolean local predicates `checkInit`,
   `checkStep`, `checkOut` (with zero circuit-size assumptions!), compiles the exact
   `(ω, st)`-summed local verification network in trivalent size
   `O(C_lk * ((M + 2^{u_init}) (1 + u_init)^{1+κ} + L (M + 2^{u_step}) (1 + u_step)^{1+κ} + (M + 2^{u_out}) (1 + u_out)^{1+κ}) + L H D_nbr 2^μ (μ + 1) W_st + L * fixedEdgeRouteCost)`.
2. **Part 2 (`detGridVerifyNet`):** Deterministic-propagation specialization: given
   `(initFn, stepFn, validFn, outFn)`, collapses the internal `st` sum uniquely to the exact
   sum over valid per-cell witnesses `ω`. -/
theorem compression_local_grid_verify :
    ∃ C_lgv : ℕ, 1 ≤ C_lgv ∧
      -- =======================================================================
      -- PART 1: General `L`-layer local witness-grid verifier (`witnessGridVerifyNet`)
      -- =======================================================================
      (∀ (k : Type) [Field k],
        (∀ ζ : ℝ, 0 < ζ →
          ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
            ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
        ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
          ∀ (K : Type) [Field K], (k →+* K) →
            ∀ (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
              (∀ (N_src N_dst w : ℕ),
                let M : ℕ := max 1 (max N_src N_dst)
                let h_c : ℕ := max 1 (Nat.clog 2 M)
                h_c ^ a ≤ w + 1 →
                let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
                  let act_out (i : Fin N_src) : Bool :=
                    input ⟨i.1 * (w + 1), by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
                    input ⟨i.1 * (w + 1) + 1 + b.1, by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let act_in (j : Fin N_dst) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1), by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                      ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
                (netVol K activeBijFun : ℝ) ≤
                  C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
              ∀ (H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c : ℕ),
                1 ≤ L → 1 ≤ w_chk →
                let L_msg : ℕ := 2 ^ μ * W_st
                let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
                K_chk ≤ 2 ^ B_c →
                let N_chk : ℕ := H * D_nbr * K_chk
                let M_st : ℕ := max 1 N_chk
                let h_st : ℕ := max 1 (Nat.clog 2 M_st)
                h_st ^ a ≤ B_e + B_c + w_chk + 1 →
                ∀ (checkInit : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool) → Bool)
                  (checkStep : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
                    (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool) → Bool)
                  (checkOut : (Fin W_st → Bool) → (Fin W_out → Bool) → Bool),
                  let outSlotW : ℕ := 1 + B_e
                  let inSlotW : ℕ := 1 + B_e + μ
                  let topoOutW : ℕ := H * D_nbr * outSlotW
                  let topoInW : ℕ := H * D_nbr * inSlotW
                  let inArrW : ℕ := H * 2 ^ μ * W_in
                  let outArrW : ℕ := H * 2 ^ μ * W_out
                  let totIn : ℕ := topoOutW + topoInW + inArrW + outArrW
                  let M_tot : ℕ := H * 2 ^ μ
                  let u_init : ℕ := W_in + W_wit + W_st
                  let u_step : ℕ := W_st + D_nbr + D_nbr * W_st + W_st
                  let u_out : ℕ := W_st + W_out
                  ∃ N : TensorNet K totIn,
                    (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                    (∀ x : Fin totIn → Bool,
                      let actOut (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨(h.1 * D_nbr + d.1) * outSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                            Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let eidOut (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨(h.1 * D_nbr + d.1) * outSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                              Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let actIn (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let eidIn (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                              Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let shiftIn (h : Fin H) (d : Fin D_nbr) : Fin μ → Bool := fun j =>
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + B_e + j.1, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let inArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_in) : Bool :=
                        x ⟨topoOutW + topoInW + (h.1 * 2 ^ μ + z.1) * W_in + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_in ≤ H * 2 ^ μ * W_in :=
                            Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inArrW] at h1 ⊢; omega⟩
                      let outArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_out) : Bool :=
                        x ⟨topoOutW + topoInW + inArrW + (h.1 * 2 ^ μ + z.1) * W_out + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_out ≤ H * 2 ^ μ * W_out :=
                            Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, outArrW] at h1 ⊢; omega⟩
                      (∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true →
                        eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      (∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true →
                        eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      N.eval x =
                        if hTopo :
                            (∀ h d, actOut h d = true →
                              ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
                            (∀ h' d', actIn h' d' = true →
                              ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
                          ∑ ω : Fin H → Fin (2 ^ μ) → (Fin W_wit → Bool),
                            ∑ st : Fin (L + 1) → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool),
                              (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                                if checkInit (inArr h z) (ω h z) (st 0 h z) = true then (1 : K) else 0) *
                              (∏ ℓ : Fin L, ∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                                let recv (d : Fin D_nbr) : Fin W_st → Bool :=
                                  if ha : actIn h d = true then
                                    let hSrc := Classical.choose (hTopo.2 h d ha)
                                    let zShift : Fin (2 ^ μ) :=
                                      ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                                        Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                                    st ℓ.castSucc hSrc zShift
                                  else fun _ => false
                                if checkStep ℓ (st ℓ.castSucc h z) (actIn h) recv (st ℓ.succ h z) = true
                                then (1 : K) else 0) *
                              (∏ h : Fin H, ∏ z : Fin (2 ^ μ),
                                if checkOut (st (Fin.last L) h z) (outArr h z) = true then (1 : K) else 0)
                        else 0) ∧
                    (N.size : ℝ) ≤
                      (C_lgv : ℝ) * (
                        C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                                (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                                ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
                        ((M_tot * (u_init + L * u_step + u_out) +
                          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
                          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
                          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
                          totIn + L + 1 : ℕ) : ℝ) +
                        (L : ℝ) * C_rt * (M_st : ℝ) *
                          ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) ∧
      -- =======================================================================
      -- PART 2: Deterministic-propagation specialization (`detGridVerifyNet`)
      -- =======================================================================
      (∀ (k : Type) [Field k],
        (∀ ζ : ℝ, 0 < ζ →
          ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
            ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
        ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
          ∀ (K : Type) [Field K], (k →+* K) →
            ∀ (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
              (∀ (N_src N_dst w : ℕ),
                let M : ℕ := max 1 (max N_src N_dst)
                let h_c : ℕ := max 1 (Nat.clog 2 M)
                h_c ^ a ≤ w + 1 →
                let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
                  let act_out (i : Fin N_src) : Bool :=
                    input ⟨i.1 * (w + 1), by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
                    input ⟨i.1 * (w + 1) + 1 + b.1, by
                      have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                      have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let act_in (j : Fin N_dst) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1), by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
                    input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                      have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                        Nat.mul_le_mul_right _ (by omega)
                      rw [Nat.add_mul, one_mul] at this; omega⟩
                  @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                      ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
                (netVol K activeBijFun : ℝ) ≤
                  C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
              ∀ (H μ L D_nbr W_in W_wit W_st W_out w_chk B_e B_c : ℕ),
                1 ≤ L → 1 ≤ w_chk →
                let L_msg : ℕ := 2 ^ μ * W_st
                let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
                K_chk ≤ 2 ^ B_c →
                let N_chk : ℕ := H * D_nbr * K_chk
                let M_st : ℕ := max 1 N_chk
                let h_st : ℕ := max 1 (Nat.clog 2 M_st)
                h_st ^ a ≤ B_e + B_c + w_chk + 1 →
                ∀ (initFn : (Fin W_in → Bool) → (Fin W_wit → Bool) → (Fin W_st → Bool))
                  (stepFn : Fin L → (Fin W_st → Bool) → (Fin D_nbr → Bool) →
                    (Fin D_nbr → Fin W_st → Bool) → (Fin W_st → Bool))
                  (validFn : (Fin W_st → Bool) → Bool)
                  (outFn : (Fin W_st → Bool) → (Fin W_out → Bool)),
                  let outSlotW : ℕ := 1 + B_e
                  let inSlotW : ℕ := 1 + B_e + μ
                  let topoOutW : ℕ := H * D_nbr * outSlotW
                  let topoInW : ℕ := H * D_nbr * inSlotW
                  let inArrW : ℕ := H * 2 ^ μ * W_in
                  let outArrW : ℕ := H * 2 ^ μ * W_out
                  let totIn : ℕ := topoOutW + topoInW + inArrW + outArrW
                  let M_tot : ℕ := H * 2 ^ μ
                  let u_init : ℕ := W_in + W_wit + W_st
                  let u_step : ℕ := W_st + D_nbr + D_nbr * W_st + W_st
                  let u_out : ℕ := W_st + W_out
                  ∃ N : TensorNet K totIn,
                    (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                    (∀ x : Fin totIn → Bool,
                      let actOut (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨(h.1 * D_nbr + d.1) * outSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                            Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let eidOut (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨(h.1 * D_nbr + d.1) * outSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * outSlotW ≤ H * D_nbr * outSlotW :=
                              Nat.mul_le_mul_right outSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoOutW, outSlotW] at h1 ⊢; omega⟩
                      let actIn (h : Fin H) (d : Fin D_nbr) : Bool :=
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let eidIn (h : Fin H) (d : Fin D_nbr) : ℕ :=
                        bitsToNat fun b : Fin B_e =>
                          x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + b.1, by
                            have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                              have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                              rw [Nat.succ_mul] at this; omega
                            have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                              Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                            rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let shiftIn (h : Fin H) (d : Fin D_nbr) : Fin μ → Bool := fun j =>
                        x ⟨topoOutW + (h.1 * D_nbr + d.1) * inSlotW + 1 + B_e + j.1, by
                          have h0 : h.1 * D_nbr + d.1 < H * D_nbr := by
                            have := Nat.mul_le_mul_right D_nbr (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * D_nbr + d.1 + 1) * inSlotW ≤ H * D_nbr * inSlotW :=
                            Nat.mul_le_mul_right inSlotW (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, topoInW, inSlotW] at h1 ⊢; omega⟩
                      let inArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_in) : Bool :=
                        x ⟨topoOutW + topoInW + (h.1 * 2 ^ μ + z.1) * W_in + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_in ≤ H * 2 ^ μ * W_in :=
                            Nat.mul_le_mul_right W_in (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, inArrW] at h1 ⊢; omega⟩
                      let outArr (h : Fin H) (z : Fin (2 ^ μ)) (b : Fin W_out) : Bool :=
                        x ⟨topoOutW + topoInW + inArrW + (h.1 * 2 ^ μ + z.1) * W_out + b.1, by
                          have h0 : h.1 * 2 ^ μ + z.1 < H * 2 ^ μ := by
                            have := Nat.mul_le_mul_right (2 ^ μ) (Nat.succ_le_of_lt h.2)
                            rw [Nat.succ_mul] at this; omega
                          have h1 : (h.1 * 2 ^ μ + z.1 + 1) * W_out ≤ H * 2 ^ μ * W_out :=
                            Nat.mul_le_mul_right W_out (Nat.succ_le_of_lt h0)
                          rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, outArrW] at h1 ⊢; omega⟩
                      (∀ h₁ d₁ h₂ d₂, actOut h₁ d₁ = true → actOut h₂ d₂ = true →
                        eidOut h₁ d₁ = eidOut h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      (∀ h₁ d₁ h₂ d₂, actIn h₁ d₁ = true → actIn h₂ d₂ = true →
                        eidIn h₁ d₁ = eidIn h₂ d₂ → h₁ = h₂ ∧ d₁ = d₂) →
                      N.eval x =
                        if hTopo :
                            (∀ h d, actOut h d = true →
                              ∃ h' d', actIn h' d' = true ∧ eidIn h' d' = eidOut h d) ∧
                            (∀ h' d', actIn h' d' = true →
                              ∃ h d, actOut h d = true ∧ eidOut h d = eidIn h' d') then
                          ∑ ω : Fin H → Fin (2 ^ μ) → (Fin W_wit → Bool),
                            let runGrid : ℕ → Fin H → Fin (2 ^ μ) → (Fin W_st → Bool) :=
                              Nat.rec
                                (fun h z => initFn (inArr h z) (ω h z))
                                (fun t prev h z =>
                                  if ht : t < L then
                                    stepFn ⟨t, ht⟩ (prev h z) (actIn h)
                                      (fun d =>
                                        if ha : actIn h d = true then
                                          let hSrc := Classical.choose (hTopo.2 h d ha)
                                          let zShift : Fin (2 ^ μ) :=
                                            ⟨z.1 ^^^ (bitsToNat (shiftIn h d) % 2 ^ μ),
                                              Nat.xor_lt_two_pow z.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
                                          prev hSrc zShift
                                        else fun _ => false)
                                  else prev h z)
                            if ∀ (h : Fin H) (z : Fin (2 ^ μ)),
                                validFn (runGrid L h z) = true ∧ outArr h z = outFn (runGrid L h z)
                            then (1 : K) else 0
                        else 0) ∧
                    (N.size : ℝ) ≤
                      (C_lgv : ℝ) * (
                        C_lk * (((M_tot + 2 ^ u_init : ℕ) : ℝ) * ((1 + (u_init : ℝ)) ^ (1 + κ)) +
                                (L : ℝ) * ((M_tot + 2 ^ u_step : ℕ) : ℝ) * ((1 + (u_step : ℝ)) ^ (1 + κ)) +
                                ((M_tot + 2 ^ u_out : ℕ) : ℝ) * ((1 + (u_out : ℝ)) ^ (1 + κ))) +
                        ((M_tot * (u_init + L * u_step + u_out) +
                          2 ^ u_init * u_init + L * 2 ^ u_step * u_step + 2 ^ u_out * u_out +
                          L * H * D_nbr * (2 ^ μ * (μ + 1) * W_st + μ + 1) +
                          L * H * D_nbr * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) +
                          totIn + L + 1 : ℕ) : ℝ) +
                        (L : ℝ) * C_rt * (M_st : ℝ) *
                          ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) := by
  sorry

end SimpleOmega94
