-- Prove2me | Theorems.hex_ea.hex_98.Thm_KKPSpectral_BN_lambda1_nonneg
-- name    : KKPSpectral.BN.lambda1_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:52.652583+00:00
-- url     : https://prove2.me/theorems/ea98963a-d5f7-5155-9540-07830cb4e05f
-- title:
--   BN: lambda1 nonneg
-- statement:
--   **SP17.** The largest adjacency eigenvalue is nonnegative.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L321-L335
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L321-L335

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.lambda1_nonneg [Nonempty V] : 0 ≤ lambda1 G := by sorry

alias «BN».«lambda1_nonneg» := KKPSpectral.BN.lambda1_nonneg
