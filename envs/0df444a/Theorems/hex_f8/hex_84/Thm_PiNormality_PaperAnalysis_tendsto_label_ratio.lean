-- Prove2me | Theorems.hex_f8.hex_84.Thm_PiNormality_PaperAnalysis_tendsto_label_ratio
-- name    : PiNormality.PaperAnalysis.tendsto_label_ratio
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:38:39.536193+00:00
-- url     : https://prove2.me/theorems/f8840a02-b5ba-5880-96e6-fd82bf579d13
-- title:
--   Limit of the label count divided by the interpolation row count
-- statement:
--   Let $K$ be a positive integer, let $m$ be the number of integer denominators $q_i\ge2$, let $v_0,\theta$ be positive rationals, and let $A,w_0>0$. For height $H$, write $M(H)$ for the interpolation row count and $N(H)$ for the number of exponent vectors of weight at most $AH$, with weights $\lceil\log q_i\rceil$. Then $K(1+\lfloor H/w_0\rfloor)N(H)/M(H)$ tends to $(m+1)v_0 A^m/(w_0\theta^m)$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L450-L482

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem PiNormality.PaperAnalysis.tendsto_label_ratio {m : ℕ} (K : ℕ) (v0 theta : ℚ)
    (q : Fin m → ℕ) {A w0 : ℝ} (hK : 0<K) (hv : 0<v0) (hθ : 0<theta)
    (hq : ∀ i, 2≤q i) (hA : 0<A) (hw : 0<w0) :
    Tendsto (fun H : ℝ => (K:ℝ)*(1+(⌊H/w0⌋₊:ℝ))*
      ((realWeightedSimplex (MatrixArithmetic.logWeights q) (A*H)).card:ℝ) /
      MatrixCounting.rowCount K v0 theta q H) atTop
      (𝓝 (((m:ℝ)+1)*(v0:ℝ)*A^m/(w0*(theta:ℝ)^m))) := by sorry
