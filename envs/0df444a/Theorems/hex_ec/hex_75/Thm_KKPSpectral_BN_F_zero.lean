-- Prove2me | Theorems.hex_ec.hex_75.Thm_KKPSpectral_BN_F_zero
-- name    : KKPSpectral.BN.F_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:51.961545+00:00
-- url     : https://prove2.me/theorems/ec7543c2-cf6e-52de-b41e-3b67c0c62d90
-- title:
--   BN: F zero
-- statement:
--   The BN construction uses the F zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L68-L76
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L68-L76

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.F_zero : F (A := (0 : Matrix n n ℝ)) isHermitian_zero = 0 := by sorry

alias «BN».«F_zero» := KKPSpectral.BN.F_zero
