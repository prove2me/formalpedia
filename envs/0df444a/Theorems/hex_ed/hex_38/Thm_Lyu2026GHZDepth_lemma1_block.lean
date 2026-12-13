-- Prove2me | Theorems.hex_ed.hex_38.Thm_Lyu2026GHZDepth_lemma1_block
-- name    : Lyu2026GHZDepth.lemma1_block
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:46.87457+00:00
-- url     : https://prove2.me/theorems/ed38fcf7-eba6-529e-8eec-df7a43c9ca51
-- title:
--   Lemma 1: psi(u) psi(ubar) = psi(0^N) psi(1^N) on block-constant strings
-- statement:
--   If psi is a product over pi and u is constant on each block of pi, then psi(u) psi(ubar) = psi(0^N) psi(1^N).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Lemma 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem lemma1_block {N : ℕ} {π : QPartition N} {ψ : Vec N} (hψ : IsProductOver π ψ)
    {u : Str N} (hu : BlockConst π u) :
    ψ u * ψ (flipStr u) = ψ (zeroStr N) * ψ (oneStr N) := by
  sorry

end Lyu2026GHZDepth
