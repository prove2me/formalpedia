-- Prove2me | Theorems.hex_f1.hex_f9.Thm_RobustTechReg_reveal_stop_decomp
-- name    : RobustTechReg.reveal_stop_decomp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:39:22.916115+00:00
-- url     : https://prove2.me/theorems/f1f9208a-62ff-509b-bef8-b8c70b9247da
-- title:
--   Stopping levels of a revealing learning process decompose into $G$-stopping levels
-- statement:
--   **Stopping levels of a revealing learning process.**
--
--   Let $G$ be a right-continuous filtration on a technology space $L$, $\tau$ a $G$-stopping level and $C$ an event. Let $F$ be the learning process that reveals $C$ at $\tau$: $B\in F_l$ if and only if $B=(K_l\cap B_1)\cup(K_l^c\cap B_2)$ for some $B_1,B_2\in G_l$, where $K_l=C\cap\{\tau\le l\}$. Then every $F$-stopping level $\ell$ satisfies:
--
--   1. there is a $G$-stopping level $s'$ with $s'=\ell$ on $C^c$;
--   2. there is a $G$-stopping level $s''$ with $s''=\ell$ on $C$;
--   3. $\ell\wedge\tau$ is a $G$-stopping level.
--
--   So before the revelation the agent's stopping decisions are $G$-adapted, and on each cell of the revealed partition they coincide with $G$-stopping levels. The paper uses this in the proof of Lemma 5 (Step 2: "$s'$ is adapted to $G$" and "$s'_1$ is adapted to $F^\epsilon$") and throughout the appendix whenever an adversarial learning process reveals an event at a stopping level. Combined with [reveal_rightCont](p2m:theorem/ce81f769-b8a4-5953-8938-18425edc2e83), it works for a continuum technology space as well as a finite one.
--
--   **Formalization Note** Parts 1–2 come from [the filter version of the modification lemma](p2m:theorem/bce8bcca-a484-5b06-b6e9-478dda678402), applied to the principal filters of $C^c$ and $C$.
-- source:
--   Koh & Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix, proof of Lemma 5, Steps 1-2, pp. 58-59 (F^ε reveals Z^ε after ℓ0; s' adapted to G, s'_1 adapted to F^ε).

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace RobustTechReg
theorem reveal_stop_decomp {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (hG : IsRightContinuous G)
    (τ : Ω → L.Lvl) (hτ : IsStopLevel G τ) (C : Set Ω) (F : Filtration L.Lvl ‹MeasurableSpace Ω›)
    (hF : ∀ (l : L.Lvl) (B : Set Ω), MeasurableSet[F l] B ↔
      ∃ B1 B2 : Set Ω, MeasurableSet[G l] B1 ∧ MeasurableSet[G l] B2 ∧
        ∀ ω, (ω ∈ B ↔ ((ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B1) ∨ (¬ (ω ∈ C ∧ τ ω ≤ l) ∧ ω ∈ B2)))
    (ℓ : Ω → L.Lvl) (hℓ : IsStopLevel F ℓ) :
    (∃ s' : Ω → L.Lvl, IsStopLevel G s' ∧ ∀ ω, ω ∉ C → s' ω = ℓ ω) ∧
      (∃ s'' : Ω → L.Lvl, IsStopLevel G s'' ∧ ∀ ω, ω ∈ C → s'' ω = ℓ ω) ∧
      IsStopLevel G (fun ω => min (ℓ ω) (τ ω)) := by sorry
end RobustTechReg
