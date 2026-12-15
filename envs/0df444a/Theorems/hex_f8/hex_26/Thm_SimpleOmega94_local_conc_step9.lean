-- Prove2me | Theorems.hex_f8.hex_26.Thm_SimpleOmega94_local_conc_step9
-- name    : SimpleOmega94.local_conc_step9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T23:37:15.441777+00:00
-- url     : https://prove2.me/theorems/f82688b4-0813-55fe-9ce5-31e414f3c152
-- title:
--   Local Arity Concentration Step 9: Factored-Hypergraph to Canonical Bundled TensorNet Compiler
-- statement:
--   This theorem establishes the **Factored-Hypergraph to Canonical Bundled Tensor Network Compiler** (Step 9 of Lemma 7.5, `SimpleOmega94.local_arity_concentration`), translating any globally consistent factored hypergraph of frozen anchors, chunked active hubs, inter-cell seams, and multi-hop relay chains into a canonical bundled tensor network over an arbitrary field $K$.
--
--   Given a field $K$, slot and chunk parameters $(D_c, M_{\mathrm{ch}}, K_{\mathrm{anc}}, K_{\mathrm{seam}}, K_{\mathrm{rel}}, C_D)$ satisfying $K_{\mathrm{anc}} + M_{\mathrm{ch}}(2 K_{\mathrm{hub}} + K_{\mathrm{rel}}) \le D_c$ (with $K_{\mathrm{hub}} := K_{\mathrm{anc}} + K_{\mathrm{seam}} + K_{\mathrm{rel}}$), and universal symbolic evaluators `ancEvalSym` (for frozen anchors) and `hubEvalSym` (for active chunk hubs), there exist a constant $B_{\mathrm{aux}} \ge 1$, a single universal symbolic evaluator `evalSym` (independent of $T, \mathrm{numCols}, W, \mathrm{numHost}, n_{\mathrm{ext}}, \Gamma, \mathcal{N}$), and a single purely local slot compiler `compileCell` such that:
--
--   1. **Purely local slot-specification invariants:** `compileCell` maps each host cell's local parameters into $\mathrm{Fin}\,D_c$ slots — placing frozen anchors in slots $0, \dots, K_{\mathrm{anc}} - 1$, active gather-tree leaves in canonical chunk slots $\mathrm{chunkBase}(j) + i$, internal gather-tree nodes in $\mathrm{chunkBase}(j) + K_{\mathrm{hub}}, \dots, \mathrm{chunkBase}(j) + 2 K_{\mathrm{hub}} - 1$, and pass-through relay nodes in $\mathrm{chunkBase}(j) + 2 K_{\mathrm{hub}}, \dots, \mathrm{chunkBase}(j) + 2 K_{\mathrm{hub}} + K_{\mathrm{rel}} - 1$ — with degree matching the sum of external and incident bundle widths, zero self-loops, frozen anchor auxiliary length $2 + |\mathrm{ancAux}(a)|$, and active auxiliary length bounded by $B_{\mathrm{aux}}(\lfloor \log_2 \max(w_{\min}, \mathrm{maxW}) \rfloor + 1) + \mathrm{maxHubAux}$.
--
--   2. **Global canonical bundled compilation and exact contraction identity:** For every distance-$2$-colored host graph $\Gamma$ and every globally consistent factored hypergraph (consisting of frozen anchors carrying disjoint external bits, active chunk hubs, symmetric inter-cell seams, and multi-hop relay chains of width $\le w_{\min}$), there exists a canonical bundled tensor network matching `compileCell` slot-for-slot on $\mathrm{Fin}\,\mathrm{numHost} \times \mathrm{Fin}\,D_c$ with:
--      - zero frozen–frozen internal wires and all external wires attached exclusively to frozen anchors;
--      - active bundle degree $\le 3$ and every bundle width $\ge w_{\min}$;
--      - explicit frozen-anchor arity bounds, active max-arity bounds, and global active arity sum bounds; and
--      - exact tensor-network evaluation equality between the compiled network `𝒩.eval x` (evaluated via `evalSym`) and the original factored hypergraph sum over anchor, seam, and relay wire assignments.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 9 (Factored-Hypergraph → Canonical Bundled `TensorNet` Compiler):**
Given any field `K`, slot/chunk/leaf parameters `(D_c, M_ch, K_anc, K_seam, K_rel, C_D)` with
`K_anc + M_ch * (2 * (K_anc + K_seam + K_rel) + K_rel) ≤ D_c`, and arbitrary universal symbolic
evaluators `ancEvalSym` (for frozen anchors) and `hubEvalSym` (for active chunk hubs), produces:
1. A single universal symbolic evaluator `evalSym` (3-tag dispatch: frozen anchor / gather-tree
   node / degree-2 equality relay node) independent of `(T, numCols, W, numHost, nExt, Γ, 𝒩)`;
2. A single purely local slot compiler `compileCell` (with explicit aux-bit bound constant `B_aux`
   independent of `w_min` and leaf widths) placing frozen anchors at `0 .. K_anc - 1`, active
   gather-tree leaves at fixed canonical slots `chunkBase j + i`, internal gather-tree nodes at
   `chunkBase j + K_hub .. chunkBase j + 2 * K_hub - 1`, and pass-through relay nodes at
   `chunkBase j + 2 * K_hub .. chunkBase j + 2 * K_hub + K_rel - 1`;
3. For every properly 2-hop colored host graph and globally consistent factored hypergraph
   (anchors, chunk hubs, symmetric seams, and multi-hop relay chains of width `≤ w_min`), a
   canonical bundled `TensorNet` matching `compileCell` slot-for-slot, having zero frozen–frozen
   wires, active bundle degree `≤ 3`, bundle widths `≥ w_min`, exact frozen/active arity and
   global active arity sum bounds, and the exact `TensorNet.eval` contraction identity. -/
theorem local_conc_step9 :
    ∀ (K : Type) [Field K]
      (D_c M_ch K_anc K_seam K_rel C_D : ℕ),
      1 ≤ M_ch → ∀ (hKanc : 1 ≤ K_anc), 1 ≤ C_D →
      let K_hub : ℕ := K_anc + K_seam + K_rel
      ∀ (hDc : K_anc + M_ch * (2 * K_hub + K_rel) ≤ D_c),
      ∀ (ancEvalSym :
          ∀ (d_out : ℕ) (refDegs : List ℕ),
            List Bool →
            ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) →
            (Fin d_out → Bool) → K)
        (hubEvalSym :
          List Bool → ∀ (k : ℕ) (w : Fin k → ℕ),
            (∀ i : Fin k, Fin (w i) → Bool) → K),
        ∃ (B_aux : ℕ)
          (evalSym :
            ∀ (d_out : ℕ) (refDegs : List ℕ),
              List Bool →
              ((i : Fin refDegs.length) → (Fin (refDegs[i]) → Bool) → K) →
              (Fin d_out → Bool) → K)
          (compileCell :
            ∀ (numCols w_min : ℕ),
              Fin numCols →
              Bool →
              (Fin K_anc → Bool) →
              (Fin K_anc → ℕ) →
              (Fin K_anc → List (Fin C_D)) →
              (Fin K_anc → List Bool) →
              (Fin K_anc → Fin M_ch → ℕ) →
              (Fin K_seam → Bool) →
              (Fin K_seam → Fin numCols) →
              (Fin K_seam → Fin K_seam) →
              (Fin K_seam → Fin M_ch → ℕ) →
              (Fin K_rel → Bool) →
              (Fin K_rel → Fin numCols) →
              (Fin K_rel → Bool) →
              (Fin K_rel → Fin K_rel) →
              (Fin K_rel → Fin M_ch → ℕ) →
              (Fin M_ch → List Bool) →
              (Fin K_rel → Bool) →
              (Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel) →
              Fin D_c →
              Option (Bool × ℕ × List (Fin C_D) × List Bool × ℕ ×
                (Fin numCols × Fin D_c → ℕ))),
          1 ≤ B_aux ∧
          -- Purely local slot-spec invariants of `compileCell`
          (∀ (numCols w_min : ℕ) (hnc : numCols ≤ C_D) (hwm : 1 ≤ w_min)
              (myCol : Fin numCols) (hubPres : Bool)
              (ancPres : Fin K_anc → Bool) (ancExtCnt : Fin K_anc → ℕ)
              (ancRefs : Fin K_anc → List (Fin C_D)) (ancAux : Fin K_anc → List Bool)
              (ancChunkW : Fin K_anc → Fin M_ch → ℕ)
              (seamPres : Fin K_seam → Bool) (seamNbrCol : Fin K_seam → Fin numCols)
              (seamNbrIdx : Fin K_seam → Fin K_seam) (seamChunkW : Fin K_seam → Fin M_ch → ℕ)
              (hubRelPres : Fin K_rel → Bool) (hubRelNbrCol : Fin K_rel → Fin numCols)
              (hubRelNbrIsPass : Fin K_rel → Bool) (hubRelNbrIdx : Fin K_rel → Fin K_rel)
              (hubRelW : Fin K_rel → Fin M_ch → ℕ) (hubAux : Fin M_ch → List Bool)
              (passPres : Fin K_rel → Bool)
              (passEnd : Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel)
              (maxW maxHubAux : ℕ),
              (∀ a j, ancPres a = true → ancChunkW a j ≤ maxW) →
              (∀ r j, seamPres r = true → seamChunkW r j ≤ maxW) →
              (∀ q j, hubRelPres q = true → hubRelW q j ≤ w_min) →
              (∀ j, (hubAux j).length ≤ maxHubAux) →
              ∀ s : Fin D_c,
                match compileCell numCols w_min myCol hubPres ancPres ancExtCnt ancRefs ancAux
                    ancChunkW seamPres seamNbrCol seamNbrIdx seamChunkW hubRelPres hubRelNbrCol
                    hubRelNbrIsPass hubRelNbrIdx hubRelW hubAux passPres passEnd s with
                | none => True
                | some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) =>
                  dOut = extCnt + ∑ cs : Fin numCols × Fin D_c, nbrBW cs ∧
                  nbrBW (myCol, s) = 0 ∧
                  (isFrz = true →
                    ∃ a : Fin K_anc,
                      s.1 = a.1 ∧ ancPres a = true ∧ refIdxs = ancRefs a ∧
                      auxB.length = 2 + (ancAux a).length ∧
                      extCnt = ancExtCnt a ∧
                      dOut = ancExtCnt a + ∑ j : Fin M_ch, max (ancChunkW a j) w_min) ∧
                  (isFrz = false →
                    refIdxs = [] ∧ extCnt = 0 ∧
                    auxB.length ≤ B_aux * (Nat.log 2 (max w_min maxW) + 1) + maxHubAux)) ∧
          -- Global compilation into canonical bundled `TensorNet` + exact contraction identity
          (∀ (numHost numCols nExt numVerts w_min : ℕ),
              numCols ≤ C_D → 1 ≤ w_min →
              ∀ (adj : Fin numHost → Fin numHost → Bool),
                (∀ u v, adj u v = adj v u) →
                (∀ u, adj u u = false) →
                ∀ (col : Fin numHost → Fin numCols),
                  (∀ u v, u ≠ v →
                    (adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) → col u ≠ col v) →
                  ∀ (hubPres : Fin numHost → Bool)
                    (ancPres : Fin numHost → Fin K_anc → Bool)
                    (ancExtCnt : Fin numHost → Fin K_anc → ℕ)
                    (ancExtBit : ∀ h a, Fin (ancExtCnt h a) → Fin nExt)
                    (ancRefs : Fin numHost → Fin K_anc → List (Fin C_D))
                    (ancAux : Fin numHost → Fin K_anc → List Bool)
                    (ancChunkW : Fin numHost → Fin K_anc → Fin M_ch → ℕ)
                    (seamPres : Fin numHost → Fin K_seam → Bool)
                    (seamNbrCol : Fin numHost → Fin K_seam → Fin numCols)
                    (seamNbrIdx : Fin numHost → Fin K_seam → Fin K_seam)
                    (seamChunkW : Fin numHost → Fin K_seam → Fin M_ch → ℕ)
                    (hubRelPres : Fin numHost → Fin K_rel → Bool)
                    (hubRelNbrCol : Fin numHost → Fin K_rel → Fin numCols)
                    (hubRelNbrIsPass : Fin numHost → Fin K_rel → Bool)
                    (hubRelNbrIdx : Fin numHost → Fin K_rel → Fin K_rel)
                    (hubRelW : Fin numHost → Fin K_rel → Fin M_ch → ℕ)
                    (hubAux : Fin numHost → Fin M_ch → List Bool)
                    (passPres : Fin numHost → Fin K_rel → Bool)
                    (passEnd : Fin numHost → Fin K_rel → Fin 2 → Fin numCols × Bool × Fin K_rel)
                    -- Global active-seam & relay-chain decomposition
                    (nSeams : ℕ)
                    (seamEnd : Fin nSeams → (Fin numHost × Fin K_seam) × (Fin numHost × Fin K_seam))
                    (seamW : Fin nSeams → Fin M_ch → ℕ)
                    (nRelays : ℕ)
                    (relLen : Fin nRelays → ℕ)
                    (relNode : ∀ ρ : Fin nRelays, Fin (relLen ρ + 1) → Fin numHost × Bool × Fin K_rel)
                    (relW : Fin nRelays → Fin M_ch → ℕ),
                    -- Well-formedness hypotheses on cells, anchors, seams, and relay chains
                    (∀ h, hubPres h = true → ancPres h ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hKanc⟩ = true) →
                    (∀ h a, ancPres h a = true → hubPres h = true) →
                    (∀ h r, seamPres h r = true → hubPres h = true) →
                    (∀ h q, hubRelPres h q = true → hubPres h = true) →
                    (∀ h₁ a₁ p₁ h₂ a₂ p₂,
                      ancPres h₁ a₁ = true → ancPres h₂ a₂ = true →
                      ancExtBit h₁ a₁ p₁ = ancExtBit h₂ a₂ p₂ →
                      h₁ = h₂ ∧ a₁ = a₂ ∧ p₁.1 = p₂.1) →
                    -- Active seam well-formedness & exact coverage of `seamPres`
                    (∀ e : Fin nSeams,
                      let p₁ := (seamEnd e).1
                      let p₂ := (seamEnd e).2
                      adj p₁.1 p₂.1 = true ∧
                      seamPres p₁.1 p₁.2 = true ∧ seamPres p₂.1 p₂.2 = true ∧
                      seamNbrCol p₁.1 p₁.2 = col p₂.1 ∧ seamNbrIdx p₁.1 p₁.2 = p₂.2 ∧
                      seamNbrCol p₂.1 p₂.2 = col p₁.1 ∧ seamNbrIdx p₂.1 p₂.2 = p₁.2 ∧
                      (∀ j, seamChunkW p₁.1 p₁.2 j = seamW e j ∧ seamChunkW p₂.1 p₂.2 j = seamW e j)) →
                    (∀ e₁ e₂ : Fin nSeams,
                      (seamEnd e₁).1 = (seamEnd e₂).1 → e₁ = e₂) →
                    (∀ e₁ e₂ : Fin nSeams,
                      (seamEnd e₁).2 = (seamEnd e₂).2 → e₁ = e₂) →
                    (∀ e₁ e₂ : Fin nSeams, (seamEnd e₁).1 ≠ (seamEnd e₂).2) →
                    (∀ h r, seamPres h r = true →
                      ∃ e : Fin nSeams, (seamEnd e).1 = (h, r) ∨ (seamEnd e).2 = (h, r)) →
                    -- Relay-chain well-formedness & exact coverage of `hubRelPres` and `passPres`
                    ∀ (hRelPos : ∀ ρ, 1 ≤ relLen ρ),
                    (∀ ρ j, relW ρ j ≤ w_min) →
                    (∀ ρ, (relNode ρ ⟨0, Nat.succ_pos _⟩).2.1 = false ∧
                          (relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩).2.1 = false) →
                    (∀ ρ (t : Fin (relLen ρ + 1)), 0 < t.1 → t.1 < relLen ρ → (relNode ρ t).2.1 = true) →
                    (∀ ρ (t : Fin (relLen ρ)),
                      adj (relNode ρ ⟨t.1, Nat.lt_succ_of_lt t.2⟩).1
                          (relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).1 = true) →
                    (∀ ρ₁ t₁ ρ₂ t₂, relNode ρ₁ t₁ = relNode ρ₂ t₂ →
                      ρ₁ = ρ₂ ∧ t₁.1 = t₂.1) →
                    (∀ ρ,
                      let n0 := relNode ρ ⟨0, Nat.succ_pos _⟩
                      let n1 := relNode ρ ⟨1, Nat.lt_succ_of_le (hRelPos ρ)⟩
                      let nL := relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩
                      let nLm := relNode ρ ⟨relLen ρ - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
                      hubRelPres n0.1 n0.2.2 = true ∧
                      hubRelNbrCol n0.1 n0.2.2 = col n1.1 ∧
                      hubRelNbrIsPass n0.1 n0.2.2 = n1.2.1 ∧
                      hubRelNbrIdx n0.1 n0.2.2 = n1.2.2 ∧
                      (∀ j, hubRelW n0.1 n0.2.2 j = relW ρ j) ∧
                      hubRelPres nL.1 nL.2.2 = true ∧
                      hubRelNbrCol nL.1 nL.2.2 = col nLm.1 ∧
                      hubRelNbrIsPass nL.1 nL.2.2 = nLm.2.1 ∧
                      hubRelNbrIdx nL.1 nL.2.2 = nLm.2.2 ∧
                      (∀ j, hubRelW nL.1 nL.2.2 j = relW ρ j)) →
                    (∀ ρ (t : Fin (relLen ρ + 1)) (_ht0 : 0 < t.1) (htL : t.1 < relLen ρ),
                      let nt := relNode ρ t
                      let np := relNode ρ ⟨t.1 - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htL)⟩
                      let nn := relNode ρ ⟨t.1 + 1, Nat.succ_lt_succ htL⟩
                      passPres nt.1 nt.2.2 = true ∧
                      passEnd nt.1 nt.2.2 0 = (col np.1, np.2.1, np.2.2) ∧
                      passEnd nt.1 nt.2.2 1 = (col nn.1, nn.2.1, nn.2.2)) →
                    (∀ h q, hubRelPres h q = true →
                      ∃ ρ : Fin nRelays,
                        relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) ∨
                        relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q)) →
                    (∀ h p, passPres h p = true →
                      ∃ (ρ : Fin nRelays) (t : Fin (relLen ρ + 1)),
                        0 < t.1 ∧ t.1 < relLen ρ ∧ relNode ρ t = (h, true, p)) →
                    -- Ref table & input tables
                    ∀ (refMap : Fin numHost → Fin C_D → Option (Fin numVerts))
                      (degIn : Fin numVerts → ℕ),
                      let cellSlot := fun h =>
                        compileCell numCols w_min (col h) (hubPres h) (ancPres h) (ancExtCnt h)
                          (ancRefs h) (ancAux h) (ancChunkW h) (seamPres h) (seamNbrCol h)
                          (seamNbrIdx h) (seamChunkW h) (hubRelPres h) (hubRelNbrCol h)
                          (hubRelNbrIsPass h) (hubRelNbrIdx h) (hubRelW h) (hubAux h)
                          (passPres h) (passEnd h)
                      ∃ (outNumVerts outNumIntEdges outNumBundles : ℕ)
                        (outDeg : Fin outNumVerts → ℕ)
                        (outWire : ∀ v : Fin outNumVerts, Fin (outDeg v) → Fin outNumIntEdges ⊕ Fin nExt)
                        (outInt : ∀ e : Fin outNumIntEdges,
                          (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                            outWire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                        (outExt : ∀ b : Fin nExt,
                          (Finset.univ.filter fun vp : Σ v : Fin outNumVerts, Fin (outDeg v) =>
                            outWire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                        (outSlot : Fin outNumVerts → Fin numHost × Fin D_c)
                        (outFrozen : Fin outNumVerts → Bool)
                        (outBundle : Fin outNumIntEdges → Fin outNumBundles)
                        (outRefs : Fin outNumVerts → List (Fin numVerts))
                        (outAux : Fin outNumVerts → List Bool),
                        Function.Injective outSlot ∧
                        -- Exact slot-by-slot match with `cellSlot` and canonical bundled `outWire`
                        (∀ h s, match cellSlot h s with
                          | none => ∀ v : Fin outNumVerts, outSlot v ≠ (h, s)
                          | some (isFrz, dOut, refIdxs, auxB, extCnt, nbrBW) =>
                            ∃ v : Fin outNumVerts,
                              outSlot v = (h, s) ∧
                              outFrozen v = isFrz ∧
                              outDeg v = dOut ∧
                              outRefs v = refIdxs.filterMap (refMap h) ∧
                              outAux v = auxB ∧
                              dOut = extCnt + ∑ cs : Fin numCols × Fin D_c, nbrBW cs ∧
                              nbrBW (col h, s) = 0 ∧
                              (∀ p : Fin (outDeg v), p.1 < extCnt ↔ ∃ b, outWire v p = Sum.inr b) ∧
                              (isFrz = true →
                                ∀ (a : Fin K_anc), s.1 = a.1 →
                                  ∀ (p : Fin (outDeg v)) (hp : p.1 < ancExtCnt h a),
                                    outWire v p = Sum.inr (ancExtBit h a ⟨p.1, hp⟩)) ∧
                              (∀ (c' : Fin numCols) (s' : Fin D_c) (h' : Fin numHost)
                                  (v' : Fin outNumVerts),
                                (h' = h ∨ adj h h' = true) → col h' = c' →
                                outSlot v' = (h', s') → v' ≠ v →
                                (Finset.univ.filter (fun e : Fin outNumIntEdges =>
                                  (∃ p, outWire v p = Sum.inl e) ∧
                                  (∃ q, outWire v' q = Sum.inl e))).card = nbrBW (c', s') ∧
                                ∀ j : ℕ, j < nbrBW (c', s') →
                                  ∃ (e : Fin outNumIntEdges)
                                    (pv : Fin (outDeg v)) (pv' : Fin (outDeg v')),
                                    pv.1 = extCnt +
                                      (∑ cs' ∈ Finset.univ.filter
                                        (fun cs' : Fin numCols × Fin D_c =>
                                          cs'.1.1 * D_c + cs'.2.1 < c'.1 * D_c + s'.1),
                                        nbrBW cs') + j ∧
                                    (match cellSlot h' s' with
                                      | none => False
                                      | some (_, _, _, _, extCnt', nbrBW') =>
                                        nbrBW' (col h, s) = nbrBW (c', s') ∧
                                        pv'.1 = extCnt' +
                                          (∑ cs' ∈ Finset.univ.filter
                                            (fun cs' : Fin numCols × Fin D_c =>
                                              cs'.1.1 * D_c + cs'.2.1 <
                                              (col h).1 * D_c + s.1),
                                            nbrBW' cs') + j) ∧
                                    outWire v pv = Sum.inl e ∧
                                    outWire v' pv' = Sum.inl e)) ∧
                        (∀ v₁ p₁ v₂ p₂ e,
                          outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                          (outSlot v₁).1 = (outSlot v₂).1 ∨
                          adj (outSlot v₁).1 (outSlot v₂).1 = true) ∧
                        -- Frozen & active structural / arity / bundle-degree / bundle-width bounds
                        let frozenSet := Finset.univ.filter (fun v => outFrozen v = true)
                        let activeSet := Finset.univ.filter (fun v => outFrozen v = false)
                        (frozenSet.card =
                          ∑ h : Fin numHost,
                            (Finset.univ.filter fun a : Fin K_anc => ancPres h a = true).card) ∧
                        (∀ v ∈ frozenSet,
                          ∃ (h : Fin numHost) (a : Fin K_anc),
                            outSlot v = (h, ⟨a.1, Nat.lt_of_lt_of_le a.2 (le_trans (Nat.le_add_right _ _) hDc)⟩) ∧
                            ancPres h a = true ∧
                            outDeg v = ancExtCnt h a + ∑ j : Fin M_ch, max (ancChunkW h a j) w_min) ∧
                        (∀ v p b, outWire v p = Sum.inr b → outFrozen v = true) ∧
                        (∀ v₁ p₁ v₂ p₂ e,
                          outWire v₁ p₁ = Sum.inl e → outWire v₂ p₂ = Sum.inl e →
                          (⟨v₁, p₁⟩ : Σ v, Fin (outDeg v)) ≠ ⟨v₂, p₂⟩ →
                          ¬ (outFrozen v₁ = true ∧ outFrozen v₂ = true)) ∧
                        (∀ v ∈ activeSet, outRefs v = []) ∧
                        (∀ v ∈ activeSet,
                          (Finset.univ.filter fun b : Fin outNumBundles =>
                            ∃ p e, outWire v p = Sum.inl e ∧ outBundle e = b).card ≤ 3) ∧
                        (∀ b : Fin outNumBundles,
                          (∃ u v : Fin outNumVerts, u ≠ v ∧
                            ∀ e : Fin outNumIntEdges, outBundle e = b →
                              ∀ w p, outWire w p = Sum.inl e → w = u ∨ w = v) ∧
                          w_min ≤ (Finset.univ.filter fun e => outBundle e = b).card) ∧
                        (∀ v ∈ activeSet,
                          outDeg v ≤ 2 * w_min ∨
                          ∃ (h : Fin numHost) (j : Fin M_ch),
                            hubPres h = true ∧
                            outDeg v ≤ 2 *
                              ((∑ a ∈ Finset.univ.filter (fun a => ancPres h a = true), ancChunkW h a j) +
                               (∑ r ∈ Finset.univ.filter (fun r => seamPres h r = true), seamChunkW h r j) +
                               (∑ q ∈ Finset.univ.filter (fun q => hubRelPres h q = true), hubRelW h q j)) +
                              3 * w_min) ∧
                        ((∑ v ∈ activeSet, outDeg v) ≤
                          (2 * Nat.log 2 K_hub + 3) *
                            ((∑ h : Fin numHost,
                                ∑ a ∈ Finset.univ.filter (fun a => ancPres h a = true),
                                  ∑ j : Fin M_ch, ancChunkW h a j) +
                             (∑ h : Fin numHost,
                                ∑ r ∈ Finset.univ.filter (fun r => seamPres h r = true),
                                  ∑ j : Fin M_ch, seamChunkW h r j) +
                             (∑ h : Fin numHost,
                                ∑ q ∈ Finset.univ.filter (fun q => hubRelPres h q = true),
                                  ∑ j : Fin M_ch, hubRelW h q j)) +
                          (Finset.univ.filter fun h : Fin numHost => hubPres h = true).card *
                            M_ch * 6 * K_hub * w_min +
                          (∑ ρ : Fin nRelays, (relLen ρ - 1)) * M_ch * (2 * w_min)) ∧
                        -- Exact `TensorNet.eval` contraction identity
                        (∀ (tablesIn : ∀ v : Fin numVerts, (Fin (degIn v) → Bool) → K)
                            (x : Fin nExt → Bool),
                          let 𝒩_out : TensorNet K nExt :=
                            { numVerts := outNumVerts
                              numIntEdges := outNumIntEdges
                              deg := outDeg
                              wire := outWire
                              int_deg_le_two := outInt
                              ext_deg_le_one := outExt
                              table := fun v =>
                                evalSym (outDeg v) ((outRefs v).map degIn) (outAux v)
                                  (fun i =>
                                    let idx : Fin (outRefs v).length :=
                                      ⟨i.1, by simpa using i.2⟩
                                    fun bits =>
                                      tablesIn ((outRefs v)[idx])
                                        (fun p => bits ⟨p.1, by simp [idx]⟩)) }
                          let AncAssign :=
                            ∀ p : (Fin numHost × Fin K_anc) × Fin M_ch,
                              Fin (if ancPres p.1.1 p.1.2 = true then ancChunkW p.1.1 p.1.2 p.2 else 0) → Bool
                          let SeamAssign :=
                            ∀ p : Fin nSeams × Fin M_ch, Fin (seamW p.1 p.2) → Bool
                          let RelAssign :=
                            ∀ p : Fin nRelays × Fin M_ch, Fin (relW p.1 p.2) → Bool
                          let packAncBit : ∀ (h : Fin numHost) (a : Fin K_anc),
                              (Fin (ancExtCnt h a) → Bool) →
                              (∀ j : Fin M_ch, Fin (ancChunkW h a j) → Bool) →
                              ℕ → Bool :=
                            fun h a extB chB p =>
                              if hp : p < ancExtCnt h a then extB ⟨p, hp⟩
                              else
                                @dite _ (∃ j : Fin M_ch,
                                    ancExtCnt h a +
                                      (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                                        max (ancChunkW h a j') w_min) ≤ p ∧
                                    p < ancExtCnt h a +
                                      (∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                                        max (ancChunkW h a j') w_min) +
                                      max (ancChunkW h a j) w_min)
                                  (Classical.propDecidable _)
                                  (fun hex =>
                                    let j := Classical.choose hex
                                    let off := p - (ancExtCnt h a +
                                      ∑ j' ∈ Finset.univ.filter (fun j' : Fin M_ch => j'.1 < j.1),
                                        max (ancChunkW h a j') w_min)
                                    if hoff : off < ancChunkW h a j then chB j ⟨off, hoff⟩
                                    else false)
                                  (fun _ => false)
                          let actLeafSet : Fin numHost → Finset (Fin K_hub) := fun h =>
                            Finset.univ.filter fun i : Fin K_hub =>
                              if h1 : i.1 < K_anc then ancPres h ⟨i.1, h1⟩ = true
                              else if h2 : i.1 < K_anc + K_seam then
                                seamPres h ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ = true
                              else
                                hubRelPres h ⟨i.1 - (K_anc + K_seam),
                                  Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ = true
                          let leafWOf : ∀ (h : Fin numHost) (j : Fin M_ch),
                              Fin (actLeafSet h).card → ℕ := fun h j idx =>
                            let i : Fin K_hub :=
                              ((actLeafSet h).orderIsoOfFin (rfl : (actLeafSet h).card = (actLeafSet h).card) idx).1
                            if h1 : i.1 < K_anc then ancChunkW h ⟨i.1, h1⟩ j
                            else if h2 : i.1 < K_anc + K_seam then
                              seamChunkW h ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩ j
                            else
                              hubRelW h ⟨i.1 - (K_anc + K_seam),
                                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩ j
                          let leafBitOf : ∀ (h : Fin numHost) (j : Fin M_ch),
                              AncAssign → SeamAssign → RelAssign →
                              Fin (actLeafSet h).card → ℕ → Bool :=
                            fun h j α_anc α_seam α_rel idx p =>
                              let i : Fin K_hub :=
                                ((actLeafSet h).orderIsoOfFin (rfl : (actLeafSet h).card = (actLeafSet h).card) idx).1
                              if h1 : i.1 < K_anc then
                                if hlt : p < (if ancPres h ⟨i.1, h1⟩ = true then ancChunkW h ⟨i.1, h1⟩ j else 0) then
                                  α_anc ((h, ⟨i.1, h1⟩), j) ⟨p, hlt⟩
                                else false
                              else if h2 : i.1 < K_anc + K_seam then
                                let r : Fin K_seam :=
                                  ⟨i.1 - K_anc, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) h2⟩
                                @dite _ (∃ e : Fin nSeams, (seamEnd e).1 = (h, r) ∨ (seamEnd e).2 = (h, r))
                                  (Classical.propDecidable _)
                                  (fun hex =>
                                    let e := Classical.choose hex
                                    if hlt : p < seamW e j then α_seam (e, j) ⟨p, hlt⟩
                                    else false)
                                  (fun _ => false)
                              else
                                let q : Fin K_rel :=
                                  ⟨i.1 - (K_anc + K_seam), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) i.2⟩
                                @dite _ (∃ ρ : Fin nRelays,
                                    relNode ρ ⟨0, Nat.succ_pos _⟩ = (h, false, q) ∨
                                    relNode ρ ⟨relLen ρ, Nat.lt_succ_self _⟩ = (h, false, q))
                                  (Classical.propDecidable _)
                                  (fun hex =>
                                    let ρ := Classical.choose hex
                                    if hlt : p < relW ρ j then α_rel (ρ, j) ⟨p, hlt⟩
                                    else false)
                                  (fun _ => false)
                          𝒩_out.eval x =
                            ∑ α_anc : AncAssign,
                              ∑ α_seam : SeamAssign,
                                ∑ α_rel : RelAssign,
                                  (∏ h : Fin numHost, ∏ a : Fin K_anc,
                                    if ha : ancPres h a = true then
                                      let refs := (ancRefs h a).filterMap (refMap h)
                                      ancEvalSym
                                        (ancExtCnt h a + ∑ j : Fin M_ch, max (ancChunkW h a j) w_min)
                                        (refs.map degIn)
                                        (ancAux h a)
                                        (fun i =>
                                          let idx : Fin refs.length :=
                                            ⟨i.1, by simpa using i.2⟩
                                          fun bits =>
                                            tablesIn (refs[idx])
                                              (fun p => bits ⟨p.1, by simp [idx]⟩))
                                        (fun p => packAncBit h a (fun q => x (ancExtBit h a q))
                                          (fun j q => α_anc ((h, a), j) ⟨q.1, by simp [ha, q.2]⟩) p.1)
                                    else 1) *
                                  (∏ h : Fin numHost,
                                    if hubPres h = true then
                                      ∏ j : Fin M_ch,
                                        hubEvalSym (hubAux h j) (actLeafSet h).card (leafWOf h j)
                                          (fun idx p => leafBitOf h j α_anc α_seam α_rel idx p.1)
                                    else 1))) := by
  sorry

end SimpleOmega94
