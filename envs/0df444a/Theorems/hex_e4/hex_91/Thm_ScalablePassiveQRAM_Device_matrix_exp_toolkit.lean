-- Prove2me | Theorems.hex_e4.hex_91.Thm_ScalablePassiveQRAM_Device_matrix_exp_toolkit
-- name    : ScalablePassiveQRAM.Device.matrix_exp_toolkit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:13.39054+00:00
-- url     : https://prove2.me/theorems/e49144f0-930c-5ecc-b9c2-814beb62dd81
-- title:
--   Matrix exponential toolkit (intertwining, unitarity, Duhamel bound)
-- statement:
--   Elementary facts about the Schrödinger propagator $e^{-itA}$ of finite complex matrices:
--
--   1. (intertwining) if $AV=VB$ for a rectangular matrix $V$, then $e^{-itA}V=Ve^{-itB}$;
--   2. (unitarity) if $A$ is Hermitian then $e^{-itA}$ is unitary;
--   3. (commuting sums) if $AB=BA$ then $e^{-it(A+B)}=e^{-itA}e^{-itB}$;
--   4. (commutation) if $AB=BA$ then $e^{-itA}B=Be^{-itA}$;
--   5. (diagonal) $e^{-it\,\mathrm{diag}(d)}=\mathrm{diag}(e^{-itd_i})$;
--   6. (Duhamel bound) for Hermitian $A,B$, $\|e^{-itA}-e^{-itB}\|\le |t|\,\|A-B\|$ in the Euclidean spectral norm.
--
--   These are the matrix-analytic tools behind Theorem 1, Theorem 6 and the perturbation estimate (60).
-- source:
--   Jain, Dalzell, Hann, Scalable Passive QRAM, STOC 2027 submission #129, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/129.pdf, proof of Theorem 1 (35)-(36) p.20, Theorem 6 p.23, eq. (60) p.28

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance matrix_exp_toolkitDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance matrix_exp_toolkitDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

/-- Elementary facts about Schrödinger evolution `evolve H t = exp(-i t H)` of finite matrices. -/
theorem matrix_exp_toolkit :
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (A : Op a) (B : Op b) (V : Matrix a b ℂ) (t : ℝ),
      A * V = V * B → evolve A t * V = V * evolve B t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A : Op a) (t : ℝ), A.IsHermitian →
      (evolve A t).conjTranspose * evolve A t = 1 ∧ evolve A t * (evolve A t).conjTranspose = 1) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A * B = B * A →
      evolve (A + B) t = evolve A t * evolve B t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A * B = B * A →
      evolve A t * B = B * evolve A t) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (d : a → ℂ) (t : ℝ),
      evolve (Matrix.diagonal d) t = Matrix.diagonal (fun i => Complex.exp (-(t:ℂ) * Complex.I * d i))) ∧
    (∀ {a : Type} [Fintype a] [DecidableEq a] (A B : Op a) (t : ℝ), A.IsHermitian → B.IsHermitian →
      spectralNorm (evolve A t - evolve B t) ≤ |t| * spectralNorm (A - B)) := by sorry

end ScalablePassiveQRAM.Device
