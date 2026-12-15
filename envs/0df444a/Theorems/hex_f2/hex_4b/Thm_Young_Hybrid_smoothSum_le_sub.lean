-- Prove2me | Theorems.hex_f2.hex_4b.Thm_Young_Hybrid_smoothSum_le_sub
-- name    : Young.Hybrid.smoothSum_le_sub
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:31.7865+00:00
-- url     : https://prove2.me/theorems/f24b6901-95ed-57e6-a7de-bfff2bd2a1a9
-- title:
--   Conductor split of Young's smooth sum
-- statement:
--   **The conductor split**: for $Y \le  Q/4$, $S \le  S_\infty  - S_{\le Y}$, where $S_\infty $ sums over all $\psi  mod qk$ and $S_{\le Y}$ over the $\psi $ of size $cond_{q'}(\psi ) r_k \le  Y$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ConductorSplit`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/ConductorSplit.lean#L140-L159

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.smoothSum_le_sub (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (hY : Y ≤ Q / 4) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α ≤ smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α -
      smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α := by sorry
