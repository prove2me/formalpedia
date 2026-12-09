-- Prove2me | Theorems.hex_f8.hex_c0.Thm_AdvFTQC_ErrorCorrection_claim_5_6
-- name    : AdvFTQC.ErrorCorrection.claim_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T08:12:23.624984+00:00
-- url     : https://prove2.me/theorems/f8c072f4-4c6a-5a81-a195-811908cabe9e
-- title:
--   Claim 5.6 — in the proof of Lemma 5.4: $(g_X-g'_X)+(e_X-e'_X)\in C_Z$ implies membership in $C_Z\cap C_X^\perp$
-- statement:
--   Let $C=(C_X,C_Z)$ be a CSS subsystem code over $\mathbb F_q$ on the qudits $V$, with distance $D$. Let $g_X,g'_X\in C_X^\perp$ and $e_X,e'_X,e_Z,e'_Z\in\mathbb F_q^V$ with $|\mathrm{supp}(e_X)\cup\mathrm{supp}(e'_X)\cup\mathrm{supp}(e_Z)\cup\mathrm{supp}(e'_Z)|<D$. If $(g_X-g'_X)+(e_X-e'_X)\in C_Z$, then $(g_X-g'_X)+(e_X-e'_X)\in C_Z\cap C_X^\perp$.
--
--   **Formalization Note** In the paper the claim sits in the proof of Lemma 5.4, Item 2, where $C$ is the subsystem product code of that lemma and the support bound is $<\lambda_{\rm in}=D$ (p. 48). The distance is in $\mathbb N_\infty$ ($\infty$ exactly when $C$ encodes no logical qudit).
--
--   Differences from the source:
--   - generalization: C is the [[|N|, |K|, D]] subsystem product code ⊗_i C^i of Lemma 5.4 → C is any CSS subsystem code (CSSCode F V) with distance D = C.dist; reason: the proof (p. 49) uses only g_X − g'_X ∈ C_X^⊥ and the definition of the distance; taking C = ⊗_i C^i gives the paper's claim
--   - encoding: D the distance → C.dist ∈ ℕ∞; reason: the paper's D is undefined when the code encodes no logical qudit; ∞ is the Lean convention and keeps the claim true there
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 5.6, p. 48 (proof on p. 49)

import Mathlib
import Definitions.hex_c1.hex_c7.Def_AdvFTQC_ErrorCorrection_Codes

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-- **Claim 5.6** (in the proof of Lemma 5.4, item 2; arXiv:2608.16857v2, p. 48). Let
`C = (C_X, C_Z)` be a CSS subsystem code on the qudits `V` with distance `D`, let
`g_X, g'_X ∈ C_X^⊥`, and let `e_X, e'_X, e_Z, e'_Z ∈ F_q^V` with
`|supp(e_X) ∪ supp(e'_X) ∪ supp(e_Z) ∪ supp(e'_Z)| < D`. If
`(g_X − g'_X) + (e_X − e'_X) ∈ C_Z`, then `(g_X − g'_X) + (e_X − e'_X) ∈ C_Z ∩ C_X^⊥`.
(The distance is in `ℕ∞`; it is `∞` exactly when `C` encodes no logical qudit.) -/
theorem claim_5_6 {F : Type} [Field F] [Fintype F] [DecidableEq F] {V : Type} [Fintype V]
    [DecidableEq V] (C : CSSCode F V) (gX g'X eX e'X eZ e'Z : V → F)
    (hg : gX ∈ dual C.CX) (hg' : g'X ∈ dual C.CX)
    (he : ((((Finset.univ.filter fun v => eX v ≠ 0) ∪ Finset.univ.filter fun v => e'X v ≠ 0) ∪
      Finset.univ.filter fun v => eZ v ≠ 0) ∪ Finset.univ.filter fun v => e'Z v ≠ 0).card <
        C.dist)
    (h : (gX - g'X) + (eX - e'X) ∈ C.CZ) :
    (gX - g'X) + (eX - e'X) ∈ C.CZ ⊓ dual C.CX := by sorry

end AdvFTQC.ErrorCorrection
