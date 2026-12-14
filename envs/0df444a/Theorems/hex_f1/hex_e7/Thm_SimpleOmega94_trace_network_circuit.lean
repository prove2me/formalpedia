-- Prove2me | Theorems.hex_f1.hex_e7.Thm_SimpleOmega94_trace_network_circuit
-- name    : SimpleOmega94.trace_network_circuit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T14:29:34.132702+00:00
-- url     : https://prove2.me/theorems/f1e72b96-741f-570c-9186-e4ddcc04783e
-- title:
--   XOR-shifted trace network with explicit row-table Boolean circuit (Lemma 8.1(2))
-- statement:
--   **Lemma 8.1(2) with Explicit Row-Table Boolean Circuit (XOR-Shifted Trace Network):**
--
--   Let $p$ be a prime, $w \ge 1$ a word size, $\mathrm{prog}$ a nondeterministic $w$-bit word-RAM program, and $T, R \ge 1$ with $R \le 2^w$. Set $\nu := \lceil \log_2(R + 2T + 1)\rceil$, so $R + 2T < 2^\nu \le 2(R + 2T)$.
--
--   There exists a universal constant $C_3 \ge 1$ and an XOR-shifted masked host network over $\mathbb{F}_2^\nu$ with:
--   - at most $C_3(|\mathrm{prog}| + 1)(w + \nu + 1)^4$ positions and single-bit edges, local degree $\le 3$ at every position, injective port incidence, and edge shifts restricted to the $2\nu + 1$ masks $0$, carry masks $2^{k+1} - 1$ ($k < \nu$), and Batcher bitonic masks $2^q$ ($q < \nu$);
--   - $\{0, 1\}$-valued local tables $\mathrm{tableOf}(D, v, x, a) \in \{0, 1\} \subseteq \mathbb{F}_p$ whose row-$x$ tables depend only on the single memory word $D[x]$ when $x < R$ and are independent of $D$ when $x \ge R$;
--   - a fan-in-$2$ Boolean circuit of size at most
--     \[
--       g_{\mathrm{tab}} \;\le\; C_3(|\mathrm{prog}| + 1)^2 (w + \nu + 1)^8
--     \]
--     computing $\mathrm{tableOf}(D, v, x, a)$ from the binary encodings of the position index $v$, row index $x \in \mathbb{F}_2^\nu$, word $D[x]$ (zeroed if $x \ge R$), and local port assignment $a \in \{0, 1\}^3$;
--   - exact scalar evaluation matching the step-bounded nondeterministic acceptance count modulo $p$:
--     \[
--       \operatorname{val}\bigl(M_{\mathrm{trace}}(D)\bigr) \;=\; Z_{\mathrm{prog}, T}(D) \;\in\; \mathbb{F}_p
--     \]
--     for every initial memory tape $D$ supported on $\{0, \dots, R - 1\}$.
--
--   This refinement of `SimpleOmega94.trace_network` Part~(2) exposes the polynomial-size row-table circuit required by the Section~8 cell-code evaluator $U_\ell$ to expand bucketed trace rows within a $\operatorname{poly}(\ell)$ circuit budget.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace SimpleOmega94

/-- **Lemma 8.1(2) with explicit polynomial-size row-table circuit:**
Refines `trace_network` Part (2) by also exposing a fan-in-2 Boolean circuit of size
`≤ C₃ * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8` that computes the `{0, 1}`-valued table entry
`tableOf D v x a` from the binary encodings of `(v, x, if bitsToNat x < R then D (bitsToNat x) else 0, a)`.
This lets the cell-code evaluator `U_ℓ` in Section 8 expand buckets in `poly(ℓ)` circuit size
and compile via `trace_network` Part (1a). -/
theorem trace_network_circuit :
    ∃ C₃ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (prog : RAMProgram) (T R : ℕ),
      1 ≤ w → 1 ≤ T → 1 ≤ R → R ≤ 2 ^ w →
      let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
      R + 2 * T < 2 ^ ν ∧ 2 ^ ν ≤ 2 * (R + 2 * T) ∧
      ∃ (numPos numEdges : ℕ)
        (src dst : Fin numEdges → Fin numPos)
        (shift : Fin numEdges → (Fin ν → Bool))
        (localDeg : Fin numPos → ℕ)
        (localPort : ∀ v : Fin numPos, Fin (localDeg v) → Σ _e : Fin numEdges, Fin 1 × Bool)
        (localPort_valid : ∀ v p',
          let info := localPort v p'
          (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
        (tableOf : (ℕ → BitVec w) → ∀ v : Fin numPos,
          (Fin ν → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
        numPos ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        numEdges ≤ C₃ * (prog.length + 1) * (w + ν + 1) ^ 4 ∧
        (∀ v : Fin numPos, localDeg v ≤ 3) ∧
        (Function.Injective (fun vp : Σ v : Fin numPos, Fin (localDeg v) =>
          localPort vp.1 vp.2)) ∧
        (∀ e : Fin numEdges,
          shift e = (fun _ => false) ∨
          (∃ k : Fin ν, shift e = fun j => decide (j.1 ≤ k.1)) ∨
          (∃ q : Fin ν, shift e = fun j => decide (j = q))) ∧
        (∀ D v x a, tableOf D v x a = 0 ∨ tableOf D v x a = 1) ∧
        (∀ D₁ D₂ v x, R ≤ bitsToNat x → tableOf D₁ v x = tableOf D₂ v x) ∧
        (∀ D₁ D₂ v x, bitsToNat x < R → D₁ (bitsToNat x) = D₂ (bitsToNat x) →
          tableOf D₁ v x = tableOf D₂ v x) ∧
        (let nV := Nat.clog 2 (numPos + 1)
         let ℓ_tab := nV + ν + w + 3
         ∃ (g_tab : ℕ)
           (in1 in2 : Fin g_tab → ℕ)
           (hin1 : ∀ i : Fin g_tab, in1 i < ℓ_tab + 1 + i.1)
           (hin2 : ∀ i : Fin g_tab, in2 i < ℓ_tab + 1 + i.1)
           (gateFn : Fin g_tab → Bool → Bool → Bool)
           (tabOut : Fin (ℓ_tab + 1 + g_tab)),
           g_tab ≤ C₃ * (prog.length + 1) ^ 2 * (w + ν + 1) ^ 8 ∧
           let circEval : (Fin ℓ_tab → Bool) → Fin (ℓ_tab + 1 + g_tab) → Bool := fun inp =>
             Fin.foldl g_tab
               (fun wv i =>
                 Function.update wv ⟨ℓ_tab + 1 + i.1, by omega⟩
                   (gateFn i (wv ⟨in1 i, by have := hin1 i; omega⟩)
                             (wv ⟨in2 i, by have := hin2 i; omega⟩)))
               (fun j => if h : j.1 < ℓ_tab then inp ⟨j.1, h⟩ else false)
           ∀ (D : ℕ → BitVec w) (v : Fin numPos) (x : Fin ν → Bool) (a : Fin 3 → Bool)
             (hv : localDeg v ≤ 3),
             let word : BitVec w := if bitsToNat x < R then D (bitsToNat x) else 0
             let inp : Fin ℓ_tab → Bool := fun j =>
               if h1 : j.1 < nV then Nat.testBit v.1 j.1
               else if h2 : j.1 < nV + ν then x ⟨j.1 - nV, by omega⟩
               else if h3 : j.1 < nV + ν + w then word.getLsbD (j.1 - (nV + ν))
               else a ⟨j.1 - (nV + ν + w), by omega⟩
             tableOf D v x (fun p' => a ⟨p'.1, lt_of_lt_of_le p'.2 hv⟩) =
               if circEval inp tabOut then (1 : ZMod p) else 0) ∧
        (∀ (D : ℕ → BitVec w), (∀ a, R ≤ a → D a = 0) →
          ({ mu := ν
             numPos := numPos
             numEdges := numEdges
             src := src
             dst := dst
             shift := shift
             width := fun _ => 1
             localDeg := localDeg
             localPort := localPort
             localPort_valid := localPort_valid
             table := tableOf D } : MaskedNet (ZMod p)).value =
            ramAcceptCount p prog T D) := by
  sorry

end SimpleOmega94
