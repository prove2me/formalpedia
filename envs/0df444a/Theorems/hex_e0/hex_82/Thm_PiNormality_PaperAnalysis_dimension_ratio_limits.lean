-- Prove2me | Theorems.hex_e0.hex_82.Thm_PiNormality_PaperAnalysis_dimension_ratio_limits
-- name    : PiNormality.PaperAnalysis.dimension_ratio_limits
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:40:24.824519+00:00
-- url     : https://prove2.me/theorems/e082dd8f-c131-5cbb-9625-63db76553ebe
-- title:
--   Two dimension ratios for the interpolation argument
-- statement:
--   Fix positive $K,v_0,\theta,A,B$, where $K$ is integral and the other parameters are rational. For $m$ denominators $q_i\ge2$, write $M(H)$ for the row count and $N(H)$ for the label count of weight at most $AH$. Take $w_0=B^{-m}$ and $v_0=2K\theta^m w_0$. For every real $\eta$, the ratio $\eta^2M(H)/(HN(H))$ tends to $\eta^2(B/A)^m/(2(m+1))$, and $K(1+\lfloor H/w_0\rfloor)N(H)/M(H)$ tends to $2(m+1)KA^m$. These limits fix the two dimension comparisons in Lemma 4.1.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L485-L511

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem PiNormality.PaperAnalysis.dimension_ratio_limits {m : ℕ} (K : ℕ) (v0 theta A B : ℚ) (q : Fin m → ℕ)
    (eta w0 : ℝ) (hK : 0<K) (hv : 0<v0) (hθ : 0<theta) (hA : 0<A) (hB : 0<B)
    (hq : ∀ i, 2≤q i) (hW : w0=((B:ℝ)^m)⁻¹)
    (hV : (v0:ℝ)=2*(K:ℝ)*(theta:ℝ)^m*w0) :
    Tendsto (fun H : ℝ => eta^2 * MatrixCounting.rowCount K v0 theta q H /
      (H * MatrixCounting.lowIndexCount A q H)) atTop
      (𝓝 (eta^2/(2*((m:ℝ)+1))*((B:ℝ)/A)^m)) ∧
    Tendsto (fun H : ℝ => (K:ℝ)*(1+(⌊H/w0⌋₊:ℝ))*MatrixCounting.lowIndexCount A q H /
      MatrixCounting.rowCount K v0 theta q H) atTop (𝓝 (2*((m:ℝ)+1)*K*(A:ℝ)^m)) := by sorry
