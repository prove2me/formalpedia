-- Prove2me | Definitions.hex_4d.hex_03.Def_KServer_race_step7
-- name    : KServer_race_step7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-09-01T23:11:33.668525+00:00
-- url     : https://prove2.me/theorems/4d037e7d-ab42-48d1-bf06-7448e31e055e
-- title:
--   BCR level step, recursion form
-- statement:
--   The BCR level step on the theta gluing in the form the level recursion consumes: sturdy total 3T + G/2 minus the sides' depth-kappa L1 drawdowns and lower-order losses; exact chunk count; the martingale-form variance bound (6V plus kappa (c_B+epsilon)^2-scale terms); nonempty chunks; and the output L1-sturdiness and below-floor chunk-count budgets at head-phase depths.
-- source:
--   Bansal-Cohen-Ravi style randomized k-server lower bound

import Mathlib
import Definitions.hex_d4.hex_59.Def_KServer_evader
import Definitions.hex_20.hex_ae.Def_KServer_evader_bail
import Definitions.hex_7a.hex_d6.Def_KServer_chunk_system_b
import Definitions.hex_1d.hex_ab.Def_KServer_chunk_cond
import Definitions.hex_c1.hex_94.Def_KServer_chunk_stopping
import Definitions.hex_b2.hex_33.Def_KServer_bail_append
import Definitions.hex_c2.hex_b2.Def_KServer_shadow
import Definitions.hex_09.hex_1e.Def_KServer_park_shadow
import Definitions.hex_b1.hex_06.Def_KServer_shadow2
import Definitions.hex_f3.hex_94.Def_KServer_race_sched
import Definitions.hex_03.hex_7c.Def_KServer_race_coin
import Definitions.hex_58.hex_43.Def_KServer_race_core
import Definitions.hex_88.hex_a0.Def_KServer_race_hist
import Definitions.hex_c8.hex_c6.Def_KServer_absorb
import Definitions.hex_31.hex_6b.Def_KServer_race_opt
import Definitions.hex_52.hex_ee.Def_KServer_race_cost1
import Definitions.hex_ba.hex_4b.Def_KServer_race_cost2
import Definitions.hex_46.hex_d6.Def_KServer_race_assemble
import Definitions.hex_c3.hex_96.Def_KServer_race_fix
import Definitions.hex_eb.hex_9d.Def_KServer_race_fix2
import Definitions.hex_f6.hex_81.Def_KServer_race_fix3
import Definitions.hex_c3.hex_c0.Def_KServer_race_sturdyout
import Definitions.hex_cc.hex_1c.Def_KServer_race_var3
import Definitions.hex_a1.hex_9a.Def_KServer_race_var4
import Definitions.hex_40.hex_11.Def_KServer_sturdy
import Definitions.hex_f9.hex_59.Def_KServer_race_sel
import Definitions.hex_0b.hex_d4.Def_KServer_race_total
import Definitions.hex_de.hex_c4.Def_KServer_race_exp
import Definitions.hex_f3.hex_04.Def_KServer_glue2
import Definitions.hex_49.hex_12.Def_KServer_theta_dists
import Definitions.hex_31.hex_fa.Def_KServer_fold
import Definitions.hex_1f.hex_f9.Def_KServer_race_geo

set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3200000

namespace KServer

namespace Race

open ThetaChain

/-- **The BCR level step, recursion form**: the sturdy total (no
variance loss), exact chunk count, the martingale-form variance (no
`(κ·c_B)²` range term), and the output invariants at head-phase depths.
This is the race step the level recursion consumes. -/
theorem race_step7 {X : Type*} [MetricSpace X] {s t : X} (hst : s ≠ t)
    {cB T pe : ℝ} {mL : ℕ}
    (A BL BR CC : ChunkSystemB X s t 0 cB T pe mL)
    (κ : ℕ) (ε : ℝ) (hε : 0 < ε) (hκL : κ ≤ BL.m) (hκR : κ ≤ BR.m)
    (hcB : 0 ≤ cB) (hpe0 : 0 ≤ pe) {p' : ℝ} (hpe : pe ≤ p')
    (hpeD : dist s t + pe ≤ 2 * dist s t)
    (htaut : ∀ x : X, dist s x + dist x t = dist s t)
    (hmean : ∑ l : BL.Ω, BL.P l * ∑ i, BL.size l i
      = ∑ r : BR.Ω, BR.P r * ∑ i, BR.size r i)
    {DL DR : ℝ}
    (hL1 : ∑ l : BL.Ω, BL.P l
      * max (BL.expTotal - BL.condExp BL.totalSize κ l) 0 ≤ DL)
    (hR1 : ∑ r : BR.Ω, BR.P r
      * max (BR.expTotal - BR.condExp BR.totalSize κ r) 0 ≤ DR)
    {n₀ : ℕ} (hn₀ : n₀ ≤ A.m) {DA BadA flo : ℝ}
    (hstA : ∀ n ≤ n₀, ∑ a : A.Ω, A.P a
      * max (A.expTotal - A.condExp A.totalSize n a) 0 ≤ DA)
    (hbadA : ∀ n ≤ n₀, ∑ a : A.Ω, A.P a
      * (∑ i ∈ Finset.range n,
          if A.sizeN i a < flo then (1 : ℝ) else 0) ≤ BadA)
    (h0A : ∀ a b : A.Ω, A.hist 0 a = A.hist 0 b)
    (h0L : ∀ a b : BL.Ω, BL.hist 0 a = BL.hist 0 b)
    (h0R : ∀ a b : BR.Ω, BR.hist 0 a = BR.hist 0 b)
    (hchA : ∀ (ωa : A.Ω) (i : Fin A.m), A.chunk ωa i ≠ [])
    (hchL : ∀ (ωl : BL.Ω) (i : Fin BL.m), BL.chunk ωl i ≠ [])
    (hchR : ∀ (ωr : BR.Ω) (i : Fin BR.m), BR.chunk ωr i ≠ [])
    (hchC : ∀ (ωc : CC.Ω) (i : Fin CC.m), CC.chunk ωc i ≠ [])
    {V G : ℝ} (hV0 : 0 ≤ V)
    (hVarA : ∑ a : A.Ω, A.P a * ((∑ i, A.size a i)
        - ∑ a' : A.Ω, A.P a' * ∑ i, A.size a' i) ^ 2 ≤ V)
    (hVarL : ∑ l : BL.Ω, BL.P l * ((∑ i, BL.size l i)
        - ∑ l' : BL.Ω, BL.P l' * ∑ i, BL.size l' i) ^ 2 ≤ V)
    (hVarR : ∑ r : BR.Ω, BR.P r * ((∑ i, BR.size r i)
        - ∑ r' : BR.Ω, BR.P r' * ∑ i, BR.size r' i) ^ 2 ≤ V)
    (hVarC : ∑ cc : CC.Ω, CC.P cc * ((∑ i, CC.size cc i)
        - ∑ cc' : CC.Ω, CC.P cc' * ∑ i, CC.size cc' i) ^ 2 ≤ V)
    (hG : G ≤ ∑ ω : RΩ A BL BR CC κ, RP A BL BR CC κ ε ω
        * |sumL A BL BR CC κ ω - sumR A BL BR CC κ ω|)
    {mLo' : ℕ} (hmLo : mLo' ≤ mrace A BL BR CC κ) :
    letI := stepMetric s t hst
    ∃ C' : ChunkSystemB (Step s t hst) (stepS s t hst) (stepT s t hst)
        0 cB (3 * T + G / 2 - DL - DR - (κ : ℝ) * ε / 2
          - 2 * cB) p' mLo',
      C'.m = mrace A BL BR CC κ ∧
      (∀ ω₁ ω₂ : C'.Ω, C'.hist 0 ω₁ = C'.hist 0 ω₂) ∧
      (∑ ω, C'.P ω * ((∑ i, C'.size ω i)
          - ∑ ω', C'.P ω' * (∑ i, C'.size ω' i)) ^ 2
        ≤ V + 3 * V + 2 * V + 8 * (κ : ℝ) * (cB + ε) ^ 2
          + 5 * ((κ : ℝ) * ε) ^ 2 + 10 * ((κ : ℝ) * ε / 2 + cB) ^ 2
          + 2 * cB ^ 2) ∧
      (∀ (ω : C'.Ω) (i : Fin C'.m), C'.chunk ω i ≠ []) ∧
      C'.SturdyL1 n₀ DA ∧
      (∀ n ≤ n₀, ∑ ω, C'.P ω
        * (∑ i ∈ Finset.range n,
            if C'.sizeN i ω < flo then (1 : ℝ) else 0) ≤ BadA) := by
  letI := chain3Metric X s t hst
  letI := stepMetric s t hst
  refine race_system6 A BL BR CC (GA' s t hst) (GL' s t hst)
    (GR' s t hst) (GTL' s t hst) (GTR' s t hst) (stepT s t hst) κ ε
    hε hκL hκR
    (stepRet0 s t hst) (stepRet1 s t hst) (stepRet1 s t hst)
    (stepRet2 s t hst) (stepRet2 s t hst)
    (gL0 s t hst) (gR0 s t hst) (gL1 s t hst) (gR1 s t hst)
    (gL2 s t hst) (gR2 s t hst)
    (stepRet0_lipschitz s t hst) (stepRet1_lipschitz s t hst)
    (stepRet1_lipschitz s t hst) (stepRet2_lipschitz s t hst)
    (stepRet2_lipschitz s t hst)
    (hGA_ret s t hst) (hGL_ret s t hst) (hGR_ret s t hst)
    (hGTL_ret s t hst) (hGTR_ret s t hst)
    (hGA_ne s t hst) (hGL_ne s t hst) (hGR_ne s t hst)
    (hGTL_ne s t hst) (hGTR_ne s t hst)
    (gL0_nonexp s t hst) (gR0_nonexp s t hst) (gL1_nonexp s t hst)
    (gR1_nonexp s t hst) (gL2_nonexp s t hst) (gR2_nonexp s t hst)
    (hGAL_sub s t hst) (hGAR_sub s t hst)
    (fun S => Set.Subset.rfl) (fun S => Set.Subset.rfl)
    (fun S => Set.Subset.rfl) (fun S => Set.Subset.rfl)
    (gJ0 s t hst) (gJ1L s t hst) (gJ1R s t hst) (gJ2L s t hst)
    (gJ2R s t hst) (gJ3L s t hst) (gJ3R s t hst)
    (GTL'_t s t hst) (GTR'_t s t hst)
    hchA hchL hchR hchC
    (sep := 2 * dist s t) (J := dist s t) (p' := p')
    hpe0 hpe (by
      have := dist_pos.mpr hst
      linarith)
    (fun x₁ x₂ => taut_diam s t htaut x₁ x₂) hpeD
    (hsepLR_geo s t hst) (hdicho_geo s t hst)
    h0A h0L h0R hcB
    (hd3_geo s t hst)
    hn₀ hstA hbadA
    hmLo
    (race_total3 A BL BR CC κ ε hε hκL hκR hcB hL1 hR1 hG)
    (race_var4 A BL BR CC κ ε hε hκL hκR hcB hV0 hmean hVarA hVarL
      hVarR hVarC)

end Race

end KServer


