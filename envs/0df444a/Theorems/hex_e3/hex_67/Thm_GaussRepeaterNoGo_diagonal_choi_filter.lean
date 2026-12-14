-- Prove2me | Theorems.hex_e3.hex_67.Thm_GaussRepeaterNoGo_diagonal_choi_filter
-- name    : GaussRepeaterNoGo.diagonal_choi_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:03:11.166068+00:00
-- url     : https://prove2.me/theorems/e36787b8-97b7-501c-ab01-a1f852c4c0bb
-- title:
--   A positive Choi kernel factors through its diagonal marginal filter
-- statement:
--   The Choi kernel of a completely positive map with a finite input and a diagonal input marginal is the Choi kernel of a channel preceded by its diagonal filter. This holds even with zero weights and with an infinite output basis.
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

theorem diagonal_choi_filter {I B : Type} [Fintype I] [DecidableEq I] [Nonempty B]
    (J : Matrix (I × B) (I × B) ℂ) (hJ : IsTraceClass J) (hp : J.PosSemidef)
    (w : I → ℝ) (hMarginal : ∀ i j, ∑' b : B, J (i,b) (j,b) =
      if i = j then (w i : ℂ) * (w i : ℂ) else 0) :
    ∃ E : Matrix I I ℂ → Matrix B B ℂ, IsTraceClassChannel E ∧
      ∀ (X : Matrix I I ℂ) (b c : B), (∑ i, ∑ j, X i j * J (i,b) (j,c)) =
        E (fun i j => (w i : ℂ) * (w j : ℂ) * X i j) b c := by sorry

end GaussRepeaterNoGo
