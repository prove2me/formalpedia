-- Prove2me | Theorems.hex_e1.hex_d1.Thm_FasterRandDD_remark_1
-- name    : FasterRandDD.remark_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:26.39447+00:00
-- url     : https://prove2.me/theorems/e1d1149d-a9fe-5569-9968-7d8a2e764278
-- title:
--   Remark 1 (tightness example) — two states of infidelity ε at trace distances √ε and ε
-- statement:
--   For $\varepsilon\in[0,1]$ let $|\phi\rangle=\sqrt{1-\varepsilon}\,|0\rangle+\sqrt\varepsilon\,|1\rangle$, $\rho_1=|\phi\rangle\langle\phi|$ and $\rho_2=(1-\varepsilon)|0\rangle\langle0|+\varepsilon|1\rangle\langle1|$. Then $1-\langle0|\rho_1|0\rangle=1-\langle0|\rho_2|0\rangle=\varepsilon$, while
--   $$\tfrac12\big\||0\rangle\langle0|-\rho_1\big\|_1=\sqrt\varepsilon,\qquad\tfrac12\big\||0\rangle\langle0|-\rho_2\big\|_1=\varepsilon .$$
--
--   Differences from the source:
--   - encoding: ε an infidelity (implicitly in [0,1]) → 0 ≤ ε ≤ 1; reason: needed for |ϕ⟩ to be a unit vector and ρ₂ a state; excludes only undefined cases
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Remark 1 (tightness example, Sec. V A), SM p. 18 (PDF p. 25)

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances

open Matrix

/-!
Remark 1 (tightness example) — Yi, Kim, Marvian, *Faster Randomized Dynamical Decoupling*,
arXiv:2409.18369v2, SM p. 18, Sec. V A (PDF p. 25).

For `ε ∈ [0, 1]`: `|ϕ⟩ = √(1-ε)|0⟩ + √ε|1⟩`, `ρ₁ = |ϕ⟩⟨ϕ|`, `ρ₂ = (1-ε)|0⟩⟨0| + ε|1⟩⟨1|`. Both have
infidelity `1 - ⟨0|ρ|0⟩ = ε` with `|0⟩⟨0|`, while `½‖|0⟩⟨0| - ρ₁‖₁ = √ε` and
`½‖|0⟩⟨0| - ρ₂‖₁ = ε` (`‖·‖₁` the trace norm).
-/

namespace FasterRandDD

theorem remark_1 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ϕ : Fin 2 → ℂ := ![(Real.sqrt (1 - ε) : ℂ), (Real.sqrt ε : ℂ)]
    let ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ϕ (star ϕ)
    let ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 - ε : ℝ) : ℂ), (ε : ℂ)]
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    1 - ρ₁ 0 0 = (ε : ℂ) ∧ 1 - ρ₂ 0 0 = (ε : ℂ) ∧
      QAlgorithms.traceNorm (P₀ - ρ₁) / 2 = Real.sqrt ε ∧
      QAlgorithms.traceNorm (P₀ - ρ₂) / 2 = ε := by sorry
