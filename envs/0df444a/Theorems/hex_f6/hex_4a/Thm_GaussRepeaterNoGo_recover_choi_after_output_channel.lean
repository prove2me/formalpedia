-- Prove2me | Theorems.hex_f6.hex_4a.Thm_GaussRepeaterNoGo_recover_choi_after_output_channel
-- name    : GaussRepeaterNoGo.recover_choi_after_output_channel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:02:56.160069+00:00
-- url     : https://prove2.me/theorems/f64afff6-376e-5b98-86eb-00a84350a718
-- title:
--   Choi reconstruction commutes with an output channel on a finite input corner
-- statement:
--   Applying a channel to the output half of a weighted Choi kernel and reconstructing the finite-input map gives the same output as reconstructing the map before applying the channel. The two output bases may be infinite.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 proof, reconstruction from the branch Choi kernels

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)
open QAlgorithms.RealRegisters (Hilbert)

namespace GaussRepeaterNoGo

theorem recover_choi_after_output_channel {I A B : Type} [Fintype I]
    (w : I → ℝ) (J : Matrix (I × A) (I × A) ℂ) (hJ : IsTraceClass J)
    (T : Matrix A A ℂ → Matrix B B ℂ) (hT : IsTraceClassChannel T)
    (X : Matrix I I ℂ) (b c : B) :
    (∑ i, ∑ j, ((w i : ℂ) * (w j : ℂ))⁻¹ * X i j * T (fun u v => J (i,u) (j,v)) b c) =
    T (fun u v => ∑ i, ∑ j, ((w i : ℂ) * (w j : ℂ))⁻¹ * X i j * J (i,u) (j,v)) b c := by sorry

end GaussRepeaterNoGo
