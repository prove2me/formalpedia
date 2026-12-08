-- Prove2me | Theorems.hex_e1.hex_1f.Thm_RQTClarify_eq_11
-- name    : RQTClarify.eq_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:35.701602+00:00
-- url     : https://prove2.me/theorems/e11fd7b0-3334-5d37-954d-de1f34acc84b
-- title:
--   Eq. (11) — $\mathrm{QT}|_\otimes=\mathrm{QT}|_{\text{op. ind.}}$: over $\mathbb C$, product and operationally independent sources give the same bilocal distributions
-- statement:
--   In the bilocal scenario over $\mathbb C$ (systems $A,B_1$ from source 1 and $B_2,C$ from source 2; Alice measures $A$ with POVMs $\{A_{a|x}\}_a$, Bob measures $B_1B_2$ jointly with a POVM $\{B_b\}_b$, Charlie measures $C$ with POVMs $\{C_{c|z}\}_c$), fix any finite dimensions of $A,B_1,B_2,C$, any setting sets, any finite outcome sets and any complex POVMs. Then a distribution
--   $$
--   p(a,b,c|x,z)=\operatorname{Re}\operatorname{tr}\big[\omega\,(A_{a|x}\otimes B_b\otimes C_{c|z})\big]
--   $$
--   arises from a product of complex states $\omega=\rho_{AB_1}\otimes\sigma_{B_2C}$ (Eq. (19)) if and only if it arises from a complex state $\omega$ that is operationally independent across $AB_1\,|\,B_2C$ (Eq. (20)). Hence the classes of distributions coincide: $\mathrm{QT}|_\otimes=\mathrm{QT}|_{\text{op. ind.}}$.
--
--   Differences from the source:
--   - reading: QT|⊗ = QT|op. ind. as classes of distributions of multilocal scenarios → the bilocal scenario of Eqs. (19)–(20): ProdDists ℂ κ A B C = OpIndDists ℂ κ A B C; reason: Definition 1 and App. A.3 define the compared classes of distributions only for the bilocal experiment (19)–(20), the scenario in which Eqs. (10)–(15) are used
--   - generalization: equality of the classes (unions over all finite dimensions and all POVMs) → equality for every fixed choice of dimensions and POVMs; reason: equality for each choice implies equality of the unions
--   - generalization: finite setting sets (p. 13) → arbitrary setting types X, Z (outcome types finite); reason: specializes to finite setting sets
--   - reading: (20a) labelled p|⊗; (20b) with one pair of measurements and ∃p(r), ∃p(q) → OpIndDists via RealQT.IsOpIndep sourceCut (settings-indexed families, conditional distributions); reason: (20a) is the operationally-independent-source distribution (notation slip); the setting-indexed form of (20b) is equivalent to the single-pair form
--   - encoding: operators on A ⊗ (B1 ⊗ B2) ⊗ C and on (A ⊗ B1) ⊗ (B2 ⊗ C) → matrices on the joint index ∀ i : Fin 4, κ i (bilocalEffect, sourceProduct); probabilities Re tr; reason: the reindexing between the two groupings is built into the index; Born rule over ℂ
-- source:
--   Hoffreumon and Woods, Clarifications on the Experimental Status of Real Quantum Theory, arXiv:2610.03644v1, Eq. (11), p. 14

import Mathlib
import Definitions.hex_7a.hex_e8.Def_RQTClarify_Bilocal

namespace RQTClarify

/-- **Eq. (11)** (`QT|⊗ = QT|op. ind.`, p. 14). In the bilocal scenario over `ℂ`, for any finite
dimensions of `A, B₁, B₂, C`, any setting types, any finite outcome types and any complex POVMs
`{A_{a|x}}_a`, `{B_b}_b` (on `B₁B₂`), `{C_{c|z}}_c`, the distributions obtainable with
product-state independent sources (19) are exactly those obtainable with sources operationally
independent across `AB₁ | B₂C` (20). -/
theorem eq_11 (κ : Fin 4 → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {X Z α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (A : X → α → Matrix (κ 0) (κ 0) ℂ) (B : β → Matrix (κ 1 × κ 2) (κ 1 × κ 2) ℂ)
    (C : Z → γ → Matrix (κ 3) (κ 3) ℂ)
    (hA : ∀ x, RealQT.IsPOVM (A x)) (hB : RealQT.IsPOVM B) (hC : ∀ z, RealQT.IsPOVM (C z)) :
    ProdDists ℂ κ A B C = OpIndDists ℂ κ A B C := by sorry

end RQTClarify
