-- Prove2me | Theorems.hex_e6.hex_e6.Thm_ShadowIncapacity_lemma_S2
-- name    : ShadowIncapacity.lemma_S2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:59.14338+00:00
-- url     : https://prove2.me/theorems/e6e6407e-07ae-5b96-9830-04094d59ef8a
-- title:
--   Lemma S2 — complete BKM domination implies complete less-noisy domination
-- statement:
--   Let $M:A\to E$ and $N:A\to B$ be finite-dimensional quantum channels with $M(1_A)\succ0$ and $N(1_A)\succ0$. Then $M\succeq_{cBKM}N\implies M\succeq_{cRE}N$ (S22).
--
--   Differences from the source:
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: g_σ(X) as the resolvent integral (S19) → the closed form Σ_{ij} X̃_ij X̃_ji (ln λ_i − ln λ_j)/(λ_i − λ_j) in an eigenbasis of σ (Eqs. (S44)–(S45)); reason: ∫_0^∞ ds/((λ_i+s)(λ_j+s)) = (ln λ_i − ln λ_j)/(λ_i − λ_j); same value at every faithful σ, the only σ used
--   - encoding: relative entropy D with value +∞ off support → EReal-valued relEnt (⊤ off support), base 2; reason: Lean convention; same instances
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
-- source:
--   arXiv:2607.24693v3, Lemma S2, p. S5, PDF 14

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Lemma S2** (BKM-to-relative-entropy bridge; arXiv:2607.24693v3, p. S5). Let
`M : A → E` and `N : A → B` be quantum channels with `M(1_A) ≻ 0` and `N(1_A) ≻ 0`. Then
`M ⪰_cBKM N ⟹ M ⪰_cRE N` (S22). -/
theorem lemma_S2 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (M : SOp A E) (N : SOp A B) (hM : IsChannel M) (hN : IsChannel N)
    (hM1 : (M 1).PosDef) (hN1 : (N 1).PosDef) :
    CBKM M N → CRE M N := by sorry

end ShadowIncapacity
