-- Prove2me | Theorems.hex_e9.hex_d5.Thm_Young_Hybrid_sum_not_dvd_le
-- name    : Young.Hybrid.sum_not_dvd_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:04.548146+00:00
-- url     : https://prove2.me/theorems/e9d5ee21-c8b0-5490-8aa4-9330bf6863ba
-- title:
--   Dual inequality behind Young's Lemma 2.2
-- statement:
--   The dual inequality behind Lemma 2.2, for one prime $p$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoQ`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoQ.lean#L205-L244

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

theorem Young.Hybrid.sum_not_dvd_le {Q T N D Δ₀ : ℝ} {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ.IsPrimitive) (hD : 0 ≤ D) (hΔ0 : 0 ≤ Δ₀)
    (hb : YoungBound Θ (Q * p) k T N D) (hΔ : YoungBound Θ Q k T N Δ₀) (β : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) :
    ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖dualVec (moduli Q k) k T (lamK Θ k) β x‖ ^ 2 ≤
      2 * D * betaNormSq (moduli Q k) k T β +
        2 * Δ₀ * betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β := by sorry
