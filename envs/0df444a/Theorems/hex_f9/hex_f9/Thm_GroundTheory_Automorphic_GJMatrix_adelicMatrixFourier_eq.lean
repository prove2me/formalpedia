-- Prove2me | Theorems.hex_f9.hex_f9.Thm_GroundTheory_Automorphic_GJMatrix_adelicMatrixFourier_eq
-- name    : GroundTheory.Automorphic.GJMatrix.adelicMatrixFourier_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:49.309683+00:00
-- url     : https://prove2.me/theorems/f9f9f2be-ca4b-5b74-9b86-24ebdeb0c3c9
-- title:
--   GJMatrix: adelic Matrix Fourier eq
-- statement:
--   The GJMatrix construction uses the adelic Matrix Fourier eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixSchwartz.lean#L116-L120

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}

theorem GroundTheory.Automorphic.GJMatrix.adelicMatrixFourier_eq (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ)
    (y : Matrix (Fin n) (Fin n) 𝔸[K]) :
    adelicMatrixFourier K Φ y = adelicFourierPi K (coordFun Φ) (matrixCoordT y) := by sorry
