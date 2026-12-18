-- Prove2me | Theorems.hex_f2.hex_08.Thm_DoubleDiagonal_lemma_8
-- name    : DoubleDiagonal.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:51.683465+00:00
-- url     : https://prove2.me/theorems/f2089131-4195-593f-83fd-99dbef493349
-- title:
--   Lemma 8 — Jacobian of the steady-state map at ε = 0
-- statement:
--   Under Assumption 2, for every $a>0$, every $\alpha_L$ and every point $(s_C,s_T)$ with $s_C,s_T\ge0$, with $D=a+s_C+s_T$: the map $(s_C,s_T)\mapsto(F_1,F_2)$ at $\varepsilon=0$ has Fréchet derivative given by the matrix $J$ with $A_{11}=-1-(a+s_T)/D^2$, $A_{12}=s_C/D^2$, $A_{21}=s_T/D^2$, $A_{22}=-1-(a+s_C)/D^2$ (61); $\det J=A_{11}A_{22}-A_{12}A_{21}=1+(a+D)/D^2+a/D^3$; and this is $>0$, so $J$ is nonsingular.
--
--   Differences from the source:
--   - generalization: Jacobian at the ε = 0 experimental steady state (s*_C, s*_T), α_L ∈ (0, 1) → at every (s_C, s_T) with s_C, s_T ≥ 0, for every real α_L; reason: the computation uses only D > 0; the steady state of Lemma 7 is such a point, so the source claim is the special case
--   - encoding: Jacobian matrix J → HasFDerivAt with the continuous linear map of J on ℝ × ℝ; reason: the Jacobian is the matrix of the Fréchet derivative
-- source:
--   arXiv:2610.41294v1, Lemma 8, p. 22 (PDF 22)

import Mathlib
import Definitions.hex_f8.hex_aa.Def_DoubleDiagonal_SingleExperiment

namespace DoubleDiagonal

/-- Lemma 8 (arXiv:2610.41294v1, p. 22), stated at every point `(s_C, s_T)` with
`s_C, s_T ≥ 0` (in particular at the experimental steady state of Lemma 7).  At `ε = 0` the
map `F = (F₁, F₂)` of (31)–(32) has Jacobian with respect to `(s_C, s_T)`
`J = [[A₁₁, A₁₂], [A₂₁, A₂₂]]`, `A₁₁ = −1 − (a + s_T)/D²`, `A₁₂ = s_C/D²`, `A₂₁ = s_T/D²`,
`A₂₂ = −1 − (a + s_C)/D²` with `D = a + s_C + s_T` (61), and
`det J = 1 + (a + D)/D² + a/D³ > 0`, so `J` is nonsingular. -/
theorem lemma_8 (a αL sC sT : ℝ) (ha : 0 < a) (hsC : 0 ≤ sC) (hsT : 0 ≤ sT) :
    let D := a + sC + sT
    let A11 := -1 - (a + sT) / D ^ 2
    let A12 := sC / D ^ 2
    let A21 := sT / D ^ 2
    let A22 := -1 - (a + sC) / D ^ 2
    HasFDerivAt (fun p : ℝ × ℝ => (F1 a αL 0 p.1 p.2, F2 a αL 0 p.1 p.2))
      ((A11 • ContinuousLinearMap.fst ℝ ℝ ℝ + A12 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (A21 • ContinuousLinearMap.fst ℝ ℝ ℝ + A22 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (sC, sT) ∧
    A11 * A22 - A12 * A21 = 1 + (a + D) / D ^ 2 + a / D ^ 3 ∧
    0 < 1 + (a + D) / D ^ 2 + a / D ^ 3 := by sorry

end DoubleDiagonal
