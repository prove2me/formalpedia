-- Prove2me | Theorems.hex_ed.hex_af.Thm_SimpleOmega94_compression_masked_relay
-- name    : SimpleOmega94.compression_masked_relay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T17:33:42.277294+00:00
-- url     : https://prove2.me/theorems/edaf34cb-54ed-5d90-822d-6b90564a2d36
-- title:
--   Slice-Preserving Binary Relay Tree on Masked Networks
-- statement:
--   Let $K$ be a field, and consider a loopless XOR-masked network on $H$ host positions, $E$ edges, and $2^\mu$ blocks ($\mu \in \mathbb{N}$), where every position is incident to at most $3$ kept edges (`isKeep = true`) and at most $D_{\mathrm{rel}} \ge 1$ non-kept (relay/tether) edge-ends (`isKeep = false`). Let $S_{\mathrm{split}} \ge 1$ be a parallel slice factor and set $L_t := 1 + \lceil \log_2 D_{\mathrm{rel}} \rceil$.
--
--   Then there exists a loopless host graph on $H_{\mathrm{out}} \le H (1 + 2 D_{\mathrm{rel}})$ positions with symmetric adjacency `adj`, an embedding $\mathrm{origHost} : \mathrm{Fin}\,H \hookrightarrow \mathrm{Fin}\,H_{\mathrm{out}}$, a root projection $\mathrm{relayRoot} : \mathrm{Fin}\,H_{\mathrm{out}} \to \mathrm{Fin}\,H$, slot counts $\mathrm{numSlots}(h)$ equal to $1$ on original host cells and $S_{\mathrm{split}}$ on relay host cells, and an output masked edge multiset $(E_{\mathrm{out}}, \mathrm{src}_{\mathrm{out}}, \mathrm{dst}_{\mathrm{out}}, \mathrm{shift}_{\mathrm{out}}, \mathrm{width}_{\mathrm{out}})$ such that:
--
--   1. **Bounded host degree and bounded `(neighbor, shift)` multiplicity:** Every host position $h_1$ has at most $4$ neighbors in `adj` and at most $4$ distinct `(neighbor, shift)` pairs among its incident output edges.
--   2. **Degree, width, and squared-degree bounds:** Original vertices retain their exact incident degree $\mathrm{keepWidth}(v, x) + \mathrm{relWidth}(v, x)$, each relay host cell's total degree across its $S_{\mathrm{split}}$ slices is at most $2\,\mathrm{relWidth}(\mathrm{relayRoot}(h), x)$, every nonzero relay vertex has degree at least $2 \lfloor u_{\min} / S_{\mathrm{split}} \rfloor$ whenever input widths lie in $\{0\} \cup [u_{\min}, \infty)$, and for any external degrees $\mathrm{extDeg}(v, x)$,
--      $$
--      \sum_{h, s, x} \mathrm{fullDeg}(h, s, x) \;\le\; \sum_{v, x} \mathrm{extDeg}(v, x) + 2\!\sum_{\substack{e:\,\mathrm{isKeep}\,e\\ x}} \mathrm{width}(e, x) + (4 L_t + 2)\!\sum_{\substack{e:\,\neg\mathrm{isKeep}\,e\\ x}} \mathrm{width}(e, x),
--      $$
--      $$
--      \sum_{h, s, x} \mathrm{fullDeg}(h, s, x)^2 \;\le\; \sum_{v, x}\bigl(\mathrm{extDeg}(v, x) + \mathrm{keepWidth}(v, x) + \mathrm{relWidth}(v, x)\bigr)^2 + \frac{4 L_t}{S_{\mathrm{split}}} \sum_{v, x} \mathrm{relWidth}(v, x)^2 + 16 L_t \sum_{v, x} \mathrm{relWidth}(v, x) + 8 S_{\mathrm{split}} H_{\mathrm{out}} 2^\mu.
--      $$
--   3. **Explicit universal relay split tables and exact contraction preservation:** Every relay vertex $(h, s, x)$ has degree $2(w_L + w_R)$ and carries the universal $3$-bundle split-equality table `relaySplitTab K 0 wL wR` (copying a parent bundle of width $w_L + w_R$ into left and right child bundles of widths $w_L$ and $w_R$), and contracting the relayed masked network yields the exact same scalar value over $K$ as contracting the original masked network for every choice of local tables and external inputs.
--
--   This theorem formalizes the slice-preserving binary relay-tree degree reduction used in the proof of Proposition 7.6 / Theorem 7.1 (`network_compression`): it reduces arbitrary tether/relay host degree $D_{\mathrm{rel}}$ down to constant host degree $\le 4$ and splits large relay degrees across $S_{\mathrm{split}}$ parallel slices so that both the total wire volume and the squared-degree energy stay controlled when preparing for `local_arity_concentration` and colony packing.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Explicit slice-preserving binary relay tree on a masked network (`compression_masked_relay`):**
Reduces non-kept (tether) edges of a loopless masked network (`≤ 3` kept edges and `≤ D_rel`
non-kept edge-ends per position) onto a loopless host graph of max degree `≤ 4` with `S_split`
parallel slices per relay host cell, preserving exact evaluation and minimum nonzero widths,
bounding total degree and squared degree, and giving explicit universal `relaySplitTab` tables
(at most 3 bundles: parent, left, right) on every relay vertex. -/
theorem compression_masked_relay :
    let xorVec {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)
    let perm3 : Fin 6 → Equiv.Perm (Fin 3) :=
      ![Equiv.refl (Fin 3),
        Equiv.swap (1 : Fin 3) 2,
        Equiv.swap (0 : Fin 3) 1,
        (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2),
        (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2),
        Equiv.swap (0 : Fin 3) 2]
    let relaySplitTab (K : Type) [Field K] (ord : Fin 6) (wL wR : ℕ) :
        (Fin (2 * (wL + wR)) → Bool) → K := fun y =>
      let bW : Fin 3 → ℕ := ![wL + wR, wL, wR]
      let off (k : Fin 3) : ℕ :=
        ∑ k' ∈ Finset.univ.filter (fun k' : Fin 3 => (perm3 ord k').1 < (perm3 ord k).1), bW k'
      if (∀ j : Fin wL,
            ∃ (h0 : off 0 + j.1 < 2 * (wL + wR)) (h1 : off 1 + j.1 < 2 * (wL + wR)),
              y ⟨off 0 + j.1, h0⟩ = y ⟨off 1 + j.1, h1⟩) ∧
         (∀ j : Fin wR,
            ∃ (h0 : off 0 + wL + j.1 < 2 * (wL + wR)) (h2 : off 2 + j.1 < 2 * (wL + wR)),
              y ⟨off 0 + wL + j.1, h0⟩ = y ⟨off 2 + j.1, h2⟩)
      then 1 else 0
    ∀ (K : Type) [Field K] (H E μ D_rel S_split : ℕ),
      1 ≤ D_rel → 1 ≤ S_split →
      ∀ (src dst : Fin E → Fin H)
        (shift : Fin E → (Fin μ → Bool))
        (width : Fin E → (Fin μ → Bool) → ℕ)
        (isKeep : Fin E → Bool)
        (_hNoLoop : ∀ e, src e ≠ dst e)
        (_hKeepDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = true ∧ src e = v).card +
          (Finset.univ.filter fun e => isKeep e = true ∧ dst e = v).card ≤ 3)
        (_hRelDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
          (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel),
        let relWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ src e = v), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ dst e = v),
            width e (xorVec x (shift e)))
        let keepWidth (v : Fin H) (x : Fin μ → Bool) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ src e = v), width e x) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ dst e = v),
            width e (xorVec x (shift e)))
        let L_t : ℕ := 1 + Nat.clog 2 D_rel
        ∃ (H_out : ℕ) (adj : Fin H_out → Fin H_out → Bool)
          (origHost : Fin H ↪ Fin H_out)
          (relayRoot : Fin H_out → Fin H)
          (numSlots : Fin H_out → ℕ)
          (E_out : ℕ)
          (src_out dst_out : Fin E_out → Σ h : Fin H_out, Fin (numSlots h))
          (shift_out : Fin E_out → (Fin μ → Bool))
          (width_out : Fin E_out → (Fin μ → Bool) → ℕ),
          let deg_out (h : Fin H_out) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
            (∑ e' ∈ Finset.univ.filter (fun e' => src_out e' = ⟨h, s⟩), width_out e' x) +
            (∑ e' ∈ Finset.univ.filter (fun e' => dst_out e' = ⟨h, s⟩),
              width_out e' (xorVec x (shift_out e')))
          H_out ≤ H * (1 + 2 * D_rel) ∧
          (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
          (∀ h₁, adj h₁ h₁ = false) ∧
          (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 4) ∧
          (∀ h₁, ((Finset.univ.filter fun e' : Fin E_out =>
            (src_out e').1 = h₁ ∨ (dst_out e').1 = h₁).image
              (fun e' => (if (src_out e').1 = h₁ then (dst_out e').1 else (src_out e').1,
                shift_out e'))).card ≤ 4) ∧
          (∀ v, relayRoot (origHost v) = v) ∧
          (∀ v, numSlots (origHost v) = 1) ∧
          (∀ h, h ∉ Set.range origHost → numSlots h = S_split) ∧
          (∀ h, 1 ≤ numSlots h) ∧
          (∀ e', (src_out e').1 ≠ (dst_out e').1 ∧ adj (src_out e').1 (dst_out e').1 = true) ∧
          -- Exact degree at original vertices, host-cell sums, and minimum nonzero relay width
          (∀ v s x, deg_out (origHost v) s x = keepWidth v x + relWidth v x) ∧
          (∀ h x, (∑ s : Fin (numSlots h), deg_out h s x) ≤
            if h ∈ Set.range origHost then keepWidth (relayRoot h) x + relWidth (relayRoot h) x
            else 2 * relWidth (relayRoot h) x) ∧
          (∀ u_min : ℕ, (∀ e x, width e x = 0 ∨ u_min ≤ width e x) →
            ∀ h s x, h ∉ Set.range origHost →
              deg_out h s x = 0 ∨ 2 * (u_min / S_split) ≤ deg_out h s x) ∧
          -- Total degree and squared-degree bounds across all `2^μ` blocks
          (∀ (extDeg : Fin H → (Fin μ → Bool) → ℕ),
            let fullDeg (h : Fin H_out) (s : Fin (numSlots h)) (x : Fin μ → Bool) : ℕ :=
              (if hh : h ∈ Set.range origHost then extDeg (Classical.choose hh) x else 0) +
              deg_out h s x
            (∑ h : Fin H_out, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool, fullDeg h s x) ≤
              (∑ v : Fin H, ∑ x : Fin μ → Bool, extDeg v x) +
              2 * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true),
                ∑ x : Fin μ → Bool, width e x) +
              (4 * L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false),
                ∑ x : Fin μ → Bool, width e x) ∧
            (∑ h : Fin H_out, ∑ s : Fin (numSlots h), ∑ x : Fin μ → Bool, (fullDeg h s x) ^ 2) ≤
              (∑ v : Fin H, ∑ x : Fin μ → Bool,
                (extDeg v x + keepWidth v x + relWidth v x) ^ 2) +
              (4 * L_t * (∑ v : Fin H, ∑ x : Fin μ → Bool, (relWidth v x) ^ 2)) / S_split +
              16 * L_t * (∑ v : Fin H, ∑ x : Fin μ → Bool, relWidth v x) +
              8 * S_split * H_out * 2 ^ μ) ∧
          -- Explicit `relaySplitTab` on every relay vertex and exact evaluation preservation
          ∃ (relWL relWR : ∀ (h : Fin H_out), h ∉ Set.range origHost →
              Fin (numSlots h) → (Fin μ → Bool) → ℕ)
            (relPortEquiv : ∀ (h : Fin H_out) (hh : h ∉ Set.range origHost)
              (s : Fin (numSlots h)) (x : Fin μ → Bool),
              Fin (2 * (relWL h hh s x + relWR h hh s x)) ≃
                (Σ' (e' : Fin E_out) (_ : src_out e' = ⟨h, s⟩), Fin (width_out e' x)) ⊕
                (Σ' (e' : Fin E_out) (_ : dst_out e' = ⟨h, s⟩),
                  Fin (width_out e' (xorVec x (shift_out e')))))
            (origPortEquiv : ∀ (v : Fin H) (s : Fin (numSlots (origHost v))) (x : Fin μ → Bool),
              ((Σ' (e : Fin E) (_ : src e = v), Fin (width e x)) ⊕
               (Σ' (e : Fin E) (_ : dst e = v), Fin (width e (xorVec x (shift e))))) ≃
              ((Σ' (e' : Fin E_out) (_ : src_out e' = ⟨origHost v, s⟩), Fin (width_out e' x)) ⊕
               (Σ' (e' : Fin E_out) (_ : dst_out e' = ⟨origHost v, s⟩),
                 Fin (width_out e' (xorVec x (shift_out e')))))),
            (∀ h hh s x, deg_out h s x = 2 * (relWL h hh s x + relWR h hh s x)) ∧
            ∀ (extDeg : Fin H → (Fin μ → Bool) → ℕ)
              (table : ∀ (v : Fin H) (x : Fin μ → Bool),
                (Fin (extDeg v x) → Bool) →
                ((e : Fin E) → src e = v → Fin (width e x) → Bool) →
                ((e : Fin E) → dst e = v → Fin (width e (xorVec x (shift e))) → Bool) → K)
              (ext : ∀ v x, Fin (extDeg v x) → Bool),
              (∑ assign : (e : Fin E) → (x : Fin μ → Bool) → Fin (width e x) → Bool,
                ∏ v : Fin H, ∏ x : Fin μ → Bool,
                  table v x (ext v x)
                    (fun e _ b => assign e x b)
                    (fun e _ b => assign e (xorVec x (shift e)) b)) =
              ∑ assign' : (e' : Fin E_out) → (x : Fin μ → Bool) → Fin (width_out e' x) → Bool,
                ∏ h : Fin H_out, ∏ s : Fin (numSlots h), ∏ x : Fin μ → Bool,
                  if hh : h ∈ Set.range origHost then
                    let v := Classical.choose hh
                    have hv : origHost v = h := Classical.choose_spec hh
                    let sv : Fin (numSlots (origHost v)) := s.cast (congrArg numSlots hv.symm)
                    let readPort := fun p =>
                      (match origPortEquiv v sv x p with
                      | Sum.inl ⟨e', _, b⟩ => assign' e' x b
                      | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (shift_out e')) b)
                    table v x (ext v x)
                      (fun e he b => readPort (Sum.inl ⟨e, he, b⟩))
                      (fun e he b => readPort (Sum.inr ⟨e, he, b⟩))
                  else
                    relaySplitTab K 0 (relWL h hh s x) (relWR h hh s x) (fun q =>
                      match relPortEquiv h hh s x q with
                      | Sum.inl ⟨e', _, b⟩ => assign' e' x b
                      | Sum.inr ⟨e', _, b⟩ => assign' e' (xorVec x (shift_out e')) b) := by
  sorry

end SimpleOmega94
