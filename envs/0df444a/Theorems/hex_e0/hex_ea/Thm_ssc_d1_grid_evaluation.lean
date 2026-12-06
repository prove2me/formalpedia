-- Prove2me | Theorems.hex_e0.hex_ea.Thm_ssc_d1_grid_evaluation
-- name    : ssc_d1_grid_evaluation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:32.279013+00:00
-- url     : https://prove2.me/theorems/e0ea40e4-0729-5e60-96e8-d0c92b4aff37
-- title:
--   Finite-ring computation of every port weight
-- statement:
--   The executable grid-weight evaluator agrees exactly with the port polynomial reduced at the precision of the current call, for any represented finite coefficient ring.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, evaluation of the port matrix. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation

theorem ssc_d1_grid_evaluation {X R : Type} [CommRing R] {a : ℕ} (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (p : ℕ) (φ : ZMod (2^p) →+* R) (scalar : ZMod (2^p) → X) (hscalar : ∀ x, read (scalar x)=φ x)
    (center shift r : Ssc.D1.Grid a) (z : X) :
    read (ops.gridEvaluation p scalar center shift r z)=
      (Ssc.D1.integralPortShift center shift (some r)).eval₂ (φ.comp (Ssc.D1.residueHom p)) (read z) := by sorry
