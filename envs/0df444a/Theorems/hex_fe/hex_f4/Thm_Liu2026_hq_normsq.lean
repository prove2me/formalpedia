-- Prove2me | Theorems.hex_fe.hex_f4.Thm_Liu2026_hq_normsq
-- name    : Liu2026.hq_normsq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:35:05.404651+00:00
-- url     : https://prove2.me/theorems/fef4bde5-501b-5297-b18a-d48bbdf1e1d6
-- title:
--   Lemma 4(a): h^H h = h h^H = (|alpha|^2 + |beta|^2) I
-- statement:
--   For h = [[alpha, beta], [-conj beta, conj alpha]], h^H h and h h^H both equal (|alpha|^2 + |beta|^2) I.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(a)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem hq_normsq (α β : ℂ) :
    let h : Matrix (Fin 2) (Fin 2) ℂ := !![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α]
    hᴴ * h = ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) • 1 ∧
      h * hᴴ = ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) • 1 := by
  sorry

end Liu2026
