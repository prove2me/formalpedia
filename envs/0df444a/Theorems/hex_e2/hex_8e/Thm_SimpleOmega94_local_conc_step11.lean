-- Prove2me | Theorems.hex_e2.hex_8e.Thm_SimpleOmega94_local_conc_step11
-- name    : SimpleOmega94.local_conc_step11
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T01:49:01.366622+00:00
-- url     : https://prove2.me/theorems/e28ec3ec-6748-568d-880a-5db599072af4
-- title:
--   Local Arity Concentration Step 11: 3-Layer Single-Species Algebraic Motion Engine and Potential Bounds
-- statement:
--   This theorem provides the **3-Layer Single-Species Algebraic Motion Engine and Potential Bounds** (Step 11 of Lemma 7.5, `SimpleOmega94.local_arity_concentration`), extending our coupled Frobenius residue motion to the hybrid three-layer `(A_even, A_odd, B)` architecture:
--
--   1. **Fixed-universe 3-layer Frobenius departure motion `H(s)` `(11a)`:** Over $K / \mathbb{F}_p$ with injective sites $\zeta : \mathrm{Fin}\,S \to K$, active set $\mathrm{active}$, moving site $v \in \mathrm{active} \setminus (\{o_c\} \cup \mathrm{seams})$, collector $o_c \in \mathrm{active} \setminus \mathrm{seams}$, $p$-powers $P = p^{e_P}$, $b = p^{e_b}$, and cutoff $L_{\mathrm{cut}} \ge 1$, there exist rational residue weights `w_res : Fin S → ℤ → K` (depending only on $\zeta, \mathrm{active}, v, o_c, \mathrm{seams}, L_{\mathrm{cut}}$) such that eliminating site $v$ simultaneously across the `A_even` layer ($R$ single species at $\zeta^P$), `A_odd` layer ($R$ single species at $\zeta^b$), and twin-paired Sphere-`B` layer ($2 R'$ species at $\zeta$) decomposes into a finite sum over targets $u \in \mathrm{active} \setminus \{v\}$ and energy triples $(E'_{\mathrm{ev}}, E'_{\mathrm{od}}, E'_B)$ satisfying
--      $$
--      P E'_{\mathrm{ev}} + b E'_{\mathrm{od}} + E'_B \;\le\; P(E_{\mathrm{ev}}(u) + E_{\mathrm{ev}}(v)) + b(E_{\mathrm{od}}(u) + E_{\mathrm{od}}(v)) + E_B(u) + E_B(v) + 2 J_{\max}(u)
--      $$
--      with explicit reordering sign `signH` (whose `par_od * par_od` quadratic term cancels modulo $2$), exact `twoPt` fusions on all three layers, and preserved twin parity on Sphere `B`.
--
--   2. **Single-species seam crossing and arrival motion `K(t)` `(11b)`:** Over any field $K$ with injective sites $t : \mathrm{Fin}\,S \to K$, seam $e_{\mathrm{arr}} \in \mathrm{seams}$, and collector $o_c \notin \mathrm{seams}$, moving an arriving seam excitation (transposed via `seamShiftZ` from `local_conc_step1` and fused with `w_A` of energy $M_w$) across $R$ single species decomposes into a finite sum over targets $u \in \mathrm{active} \setminus \{e_{\mathrm{arr}}\}$ obeying the single-species cutoff $J_{\max,\mathrm{arr}}(u)$ with explicit linear-in-`par_even` reordering sign `signK`.
--
--   3. **Zero-clearing single-species `A_odd` seam elimination `(11c)`:** Restores $E_O(e_{\mathrm{seam}}) = 0$ on the $R$-species `A_odd` layer with zero cleared non-seam sites, explicit linear-in-`par_odd` reordering sign, and the weighted potential bound $E''_O(o_c) + c_w \sum_{w \ne o_c} E''_O(w) \le E_O(o_c) + c_w \sum_{w \ne o_c} E_O(w) + c_w m_O$ for every $c_w \ge 3$.
--
--   4. **Chunk splitting, parity-defect sign factorization, and 3-layer arithmetic bounds `(11d)`:** Supplies the $M_{\mathrm{ch}}$-chunk splitting bijection on `StrictPartPow (M_ch * r₀) E`, the mod-$2$ parity-defect sign factorization identity, and all 3-layer single-step potential, expiration count, expiration energy, and per-cell $E_{\mathrm{cell,cap}}$ arithmetic inequalities.

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Lemma 7.5 — Step 11 (3-Layer Single-Species Algebraic Motion Engine & Potential Bounds):**
Exports the four algebraic and numerical building blocks for the 3-layer `(A_even, A_odd, B)`
cascade engine:
- **(11a)** Fixed-universe `Fin S` 3-layer coupled `(A_even` `R` single species at `ζ^P`,
  `A_odd` `R` single species at `ζ^b`, `B` `2 R'` twin species at `ζ)` char-`p` Frobenius
  departure motion `H(s)`, with explicit parity reordering sign `signH` (whose `par_od * par_od`
  quadratic term cancels mod 2).
- **(11b)** Fixed-universe `Fin S` single-species `R` seam crossing + `K(t)` arrival motion
  (`local_conc_step1` seam transposition + parity restriction on `y` + single-species `K(t)`),
  with explicit linear-in-`par_even` reordering sign `signK`.
- **(11c)** Fixed-universe `Fin S` single-species `R` zero-clearing `A_odd` seam elimination
  `seam_elim_odd_pure` (restoring `E_O e_seam = 0` with weighted potential bound for all `c_w ≥ 3`
  and explicit linear-in-`par_odd` reordering sign).
- **(11d)** Single-species `M_ch`-chunk splitting bijection on `StrictPartPow (M_ch * r₀) E`,
  the mod-2 parity-defect sign factorization identity, and the 3-layer single-step potential,
  expiration count, expiration energy, and per-cell `E_cell_cap` arithmetic inequalities. -/
theorem local_conc_step11 :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let seamShiftZ := Classical.choose local_conc_step1.1
    -- (11a) Fixed-universe `Fin S` 3-layer `(A_even, A_odd, B)` Frobenius departure motion `H(s)`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P e_b S : ℕ) (ζ : Fin S → K) (_hζ : Function.Injective ζ)
        (active : Finset (Fin S)) (v o_c : Fin S)
        (_hv : v ∈ active) (_ho : o_c ∈ active) (_hvo : v ≠ o_c)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_ho_seams : o_c ∉ seams) (_hv_seams : v ∉ seams)
        (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let b : ℕ := p ^ e_b
      let active' : Finset (Fin S) := active.erase v
      let J_max : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin S → ℤ → K,
        ∀ (R R' : ℕ) (E_ev E_od E_B : Fin S → ℕ)
          (I_ev : ∀ u : Fin S, StrictPartPow R (E_ev u))
          (I_od : ∀ u : Fin S, StrictPartPow R (E_od u))
          (I_B : ∀ u : Fin S, StrictPartPow (2 * R') (E_B u)),
          (∀ u : Fin S, u ∉ active → E_ev u = 0 ∧ E_od u = 0 ∧ E_B u = 0) →
          (∀ (u : Fin S) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_ev w).1 sp, rfl⟩))) *
          (∏ sp : Fin R,
            pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
              (cauchyVerts (m := fun w => ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                (fun w => ⟨(I_od w).1 sp, rfl⟩))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts (m := fun w => ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => ⟨(I_B w).1 sp', rfl⟩))) =
          ∑ u ∈ active',
            let between : Finset (Fin S) :=
              if u < v then Finset.univ.filter (fun w : Fin S => u < w ∧ w < v)
              else Finset.univ.filter (fun w : Fin S => v < w ∧ w ≤ u)
            let signH : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ between,
              (((∑ i ∈ (I_ev v).1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_ev w).1 sp, (2 * i + 1)) % 2) +
               ((∑ i ∈ (I_od v).1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_od w).1 sp, (2 * i + 1)) % 2)))
            let B_cap : ℕ := Int.toNat
              ((P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J_max u)
            signH *
            ∑ E'_ev : Fin (B_cap / P + 1),
              ∑ E'_od : Fin (B_cap / b + 1),
                ∑ E'_B : Fin (B_cap + 1),
                  if (P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) ≤
                        (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ) + 2 * J_max u ∧
                     E'_ev.1 % 2 = (E_ev u + E_ev v) % 2 ∧
                     E'_od.1 % 2 = (E_od u + E_od v) % 2 ∧
                     E'_B.1 % 2 = (E_B u + E_B v) % 2 then
                    w_res u (((P * E'_ev.1 + b * E'_od.1 + E'_B.1 : ℤ) -
                      (P * (E_ev u + E_ev v) + b * (E_od u + E_od v) + E_B u + E_B v : ℤ)) / 2) *
                    (∑ F_ev : StrictPartPow R E'_ev.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_ev.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_ev v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_ev u).1 sp, (2 * i + 1))
                          ⟨(I_ev u).1 sp, rfl⟩ ⟨(I_ev v).1 sp, rfl⟩ ⟨F_ev.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_ev.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_ev w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_ev.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_ev w).1 sp, by simp [hw, hv']⟩)))) *
                    (∑ F_od : StrictPartPow R E'_od.1,
                      (∏ sp : Fin R,
                        (twoPt (∑ i ∈ F_od.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_od v).1 sp, (2 * i + 1))
                          (∑ i ∈ (I_od u).1 sp, (2 * i + 1))
                          ⟨(I_od u).1 sp, rfl⟩ ⟨(I_od v).1 sp, rfl⟩ ⟨F_od.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin R,
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ b))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_od.1 sp, (2 * i + 1)
                              else if w = v then 0 else ∑ i ∈ (I_od w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_od.1 sp, by simp [hw]⟩
                              else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                              else ⟨(I_od w).1 sp, by simp [hw, hv']⟩)))) *
                    (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                      if ∀ r : Fin R',
                          (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                          (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                        (∏ sp' : Fin (2 * R'),
                          (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                            (∑ i ∈ (I_B v).1 sp', (2 * i + 1))
                            (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                            ⟨(I_B u).1 sp', rfl⟩ ⟨(I_B v).1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                        (∏ sp' : Fin (2 * R'),
                          pfaffianList (cauchyPairEntry ζ)
                            (cauchyVerts
                              (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                                else if w = v then 0 else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                              (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                                else if hv' : w = v then ⟨∅, by rw [if_neg hw, if_pos hv']; simp⟩
                                else ⟨(I_B w).1 sp', by simp [hw, hv']⟩)))
                      else 0)
                  else 0) ∧
    -- (11b) Fixed-universe `Fin S` single-species `R` seam crossing + `K(t)` arrival motion
    (∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
        (active : Finset (Fin S)) (e_arr o_c : Fin S)
        (_he : e_arr ∈ active) (_ho : o_c ∈ active) (_hne : o_c ≠ e_arr)
        (seams : Finset (Fin S)) (_hseams_sub : seams ⊆ active)
        (_he_s : e_arr ∈ seams) (_ho_s : o_c ∉ seams)
        (L_A : ℕ) (_hL : 1 ≤ L_A) (M_w E_old E_new : ℕ) (_hle : E_new + M_w ≤ E_old),
      let J_max_arr : Fin S → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin (M_w + 1) → Fin S → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin S → ℕ)
          (I_A : ∀ u : Fin S, StrictPartPow R (E_A u))
          (w_A : StrictPartPow R M_w),
          E_A e_arr = E_new →
          (∀ u : Fin S, u ∉ active → E_A u = 0) →
          (∑ a : StrictPartPow R E_old,
            (∏ sp : Fin R,
              (twoPt (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                (∑ i ∈ w_A.1 sp, (2 * i + 1))
                (∑ i ∈ a.1 sp, (2 * i + 1))
                ⟨a.1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨(I_A e_arr).1 sp, rfl⟩ : K)) *
            (∏ sp : Fin R,
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
          (∏ sp : Fin R,
            (((-1 : ℤ) ^ ((w_A.1 sp).card * ((w_A.1 sp).card + 1) / 2)) : K)) *
          ∑ j : Fin (M_w + 1),
            if (E_old + E_new + j.1) % 2 = 0 ∧ j.1 % 2 = M_w % 2 then
              ∑ u ∈ active,
                let symDiff : Finset (Fin S) :=
                  Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
                let signK : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
                  ((∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_A w).1 sp, (2 * i + 1)) % 2))
                let B_cap : ℕ := Int.toNat ((E_A u + j.1 : ℤ) + 2 * J_max_arr u)
                signK *
                ∑ E'_A : Fin (B_cap + 1),
                  if (E'_A.1 : ℤ) ≤ (E_A u + j.1 : ℤ) + 2 * J_max_arr u ∧
                     E'_A.1 % 2 = (E_A u + j.1) % 2 then
                    w_arr j u (((E'_A.1 : ℤ) - (E_A u + j.1 : ℤ)) / 2) *
                    (∑ y : StrictPartPow R j.1,
                      if ∀ sp : Fin R,
                          (∑ i ∈ y.1 sp, (2 * i + 1)) % 2 = (∑ i ∈ w_A.1 sp, (2 * i + 1)) % 2 then
                        (∏ sp : Fin R,
                          (seamShiftZ (∑ i ∈ w_A.1 sp, (2 * i + 1))
                            (∑ i ∈ y.1 sp, (2 * i + 1))
                            ⟨w_A.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ : K)) *
                        (∑ F_A : StrictPartPow R E'_A.1,
                          (∏ sp : Fin R,
                            (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                              (∑ i ∈ y.1 sp, (2 * i + 1))
                              (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                              ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                          (∏ sp : Fin R,
                            pfaffianList (cauchyPairEntry t)
                              (cauchyVerts
                                (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                                (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                                  else ⟨(I_A w).1 sp, by simp [hw]⟩))))
                      else 0)
                  else 0
            else 0) ∧
    -- (11c) Fixed-universe `Fin S` single-species `R` zero-clearing `A_odd` seam elimination
    (∀ (K : Type) [Field K] (S : ℕ) (t : Fin S → K) (_ht : Function.Injective t)
        (activeO : Finset (Fin S)) (e_seam o_c : Fin S)
        (_he : e_seam ∈ activeO) (_ho : o_c ∈ activeO) (_hne : e_seam ≠ o_c)
        (R m_O E'_O : ℕ) (E_O : Fin S → ℕ),
        E_O e_seam = 0 →
        (∀ u : Fin S, u ∉ activeO → E_O u = 0) →
        let E_tot := ∑ u ∈ activeO, E_O u
        ∃ (oValid : Fin S → Fin (E_tot + 3 * m_O + 1) → Bool)
          (oCoeff : Fin S → Fin (E_tot + 3 * m_O + 1) → K),
          (∀ (u : Fin S) (e' : Fin (E_tot + 3 * m_O + 1)), oValid u e' = true →
            let E''_O : Fin S → ℕ := fun w => if w = u then e'.1 else E_O w
            u ∈ activeO.erase e_seam ∧
            E''_O e_seam = 0 ∧
            (∀ w : Fin S, w ∉ activeO → E''_O w = 0) ∧
            e'.1 % 2 = (E_O u + m_O) % 2 ∧
            (∀ c_w : ℕ, 3 ≤ c_w →
              E''_O o_c + c_w * (∑ w ∈ activeO.erase o_c, E''_O w) ≤
                E_O o_c + c_w * (∑ w ∈ activeO.erase o_c, E_O w) + c_w * m_O)) ∧
          ∀ (I_O : ∀ u : Fin S, StrictPartPow R (E_O u))
            (w_O : StrictPartPow R m_O),
            (∑ F_O : StrictPartPow R E'_O,
              (∏ sp : Fin R,
                (twoPt (∑ i ∈ F_O.1 sp, (2 * i + 1))
                  (∑ i ∈ w_O.1 sp, (2 * i + 1)) 0
                  ⟨∅, by simp⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_O.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin R,
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun w => if w = e_seam then ∑ i ∈ F_O.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = e_seam then ⟨F_O.1 sp, by simp [hw]⟩
                      else ⟨(I_O w).1 sp, by simp [hw]⟩)))) =
            ∑ u ∈ activeO.erase e_seam,
              let symDiff : Finset (Fin S) :=
                Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u)
              let signO : K := (-1 : K) ^ (∑ sp : Fin R, ∑ w ∈ symDiff,
                ((∑ i ∈ w_O.1 sp, (2 * i + 1)) % 2) * ((∑ i ∈ (I_O w).1 sp, (2 * i + 1)) % 2))
              signO *
              ∑ e' : Fin (E_tot + 3 * m_O + 1),
                if oValid u e' = true then
                  oCoeff u e' *
                  (∑ F_out : StrictPartPow R e'.1,
                    (∏ sp : Fin R,
                      (twoPt (∑ i ∈ F_out.1 sp, (2 * i + 1))
                        (∑ i ∈ w_O.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_O u).1 sp, (2 * i + 1))
                        ⟨(I_O u).1 sp, rfl⟩ ⟨w_O.1 sp, rfl⟩ ⟨F_out.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin R,
                      pfaffianList (cauchyPairEntry t)
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_out.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_O w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_out.1 sp, by simp [hw]⟩
                            else ⟨(I_O w).1 sp, by simp [hw]⟩))))
                else 0) ∧
    -- (11d) Single-species chunk splitting + parity-defect sign identity + 3-layer potential bounds
    ((∀ (M_ch r₀ E : ℕ), 1 ≤ M_ch → 1 ≤ r₀ →
        ∃ eChunk :
          StrictPartPow (M_ch * r₀) E ≃
          Σ e : { e : Fin M_ch → Fin (E + 1) // (∑ j : Fin M_ch, (e j).1) = E },
            ∀ j : Fin M_ch, StrictPartPow r₀ (e.1 j).1,
          ∀ (F : StrictPartPow (M_ch * r₀) E) (j : Fin M_ch) (sp : Fin r₀),
            ((eChunk F).2 j).1 sp =
              F.1 ⟨j.1 * r₀ + sp.1, by
                have hj := j.2; have hsp := sp.2
                calc j.1 * r₀ + sp.1 < j.1 * r₀ + r₀ := Nat.add_lt_add_left hsp _
                  _ = (j.1 + 1) * r₀ := by ring
                  _ ≤ M_ch * r₀ := Nat.mul_le_mul_right _ hj⟩) ∧
     (∀ a_ev a_od b_ev b_od : ℕ,
        (a_ev * b_ev + a_od * b_od) % 2 =
          (((a_ev + a_od) % 2) * b_od + a_od * ((b_ev + b_od) % 2) +
           ((a_ev + a_od) % 2) * ((b_ev + b_od) % 2)) % 2) ∧
     -- 3-layer `H(s)` single-step potential inequalities
     (∀ (P b H_en g s_cnt m_A m_O m_B E_ev_u E_od_u E_B_u E'_ev E'_od E'_B : ℕ),
        1 ≤ P → 1 ≤ b → 1 ≤ g → s_cnt ≤ g →
        let L_cut : ℕ := P * (m_A + H_en) + b * m_O + m_B + 1
        ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) + 2 * (-1) →
          P * E'_ev + b * E'_od + E'_B ≤ P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B) ∧
        ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) +
              2 * (s_cnt * (L_cut - 1) : ℤ) →
          P * E'_ev + b * E'_od + E'_B ≤
            P * E_ev_u + b * E_od_u + E_B_u +
              (1 + 5 * g) * (P * (m_A + H_en) + b * m_O + m_B)) ∧
        (E_od_u = 0 → E_B_u = 0 →
          (P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (E_ev_u + m_A) + b * (E_od_u + m_O) + E_B_u + m_B : ℤ) + 2 * (-(L_cut : ℤ)) →
          E'_ev + m_A + 2 * H_en ≤ E_ev_u ∧
          P * E'_ev + b * E'_od + E'_B + P * (m_A + 2 * H_en) + b * m_O + m_B ≤ P * E_ev_u)) ∧
     -- 3-layer expiration `H(s)` bounds (killing all seams)
     (∀ (P b g s_cnt E_max m_A m_O m_B E_ev_e E'_ev E'_od E'_B : ℕ),
        1 ≤ P → 1 ≤ b → s_cnt ≤ g → E_ev_e ≤ E_max →
        let L_exp_3 : ℕ := P * (E_max + m_A + 1) + b * m_O + m_B + 1
        (¬ ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
              (P * (E_ev_e + m_A) + b * (0 + m_O) + 0 + m_B : ℤ) + 2 * (-(L_exp_3 : ℤ)))) ∧
        ((P * E'_ev + b * E'_od + E'_B : ℤ) ≤
            (P * (0 + m_A) + b * (0 + m_O) + 0 + m_B : ℤ) + 2 * (s_cnt * (L_exp_3 - 1) : ℤ) →
          P * E'_ev + b * E'_od + E'_B ≤ (2 * g + 1) * (P * (E_max + m_A + 1) + b * m_O + m_B))) ∧
     -- Global expiration count, expiration energy, and per-cell `E_cell_cap` bounds
     (∀ (D g W T H_en N_cross N_exp : ℕ),
        1 ≤ g → 1 ≤ T → 4 * 10 ^ 10 ≤ D →
        T * N_cross ≤ 17688 * D * W →
        D ^ 4 * N_exp ≤ N_cross →
        N_exp ≤ W / (D * T) ∧
        T * (N_exp * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤ (1 + 5 * g) * W * H_en ∧
        (2 * g + 1) * 1650000 * D ^ 2 * H_en ≤ (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en ∧
        (1 + 5 * g) * (330000 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤
          (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en)) := by
  sorry

end SimpleOmega94
