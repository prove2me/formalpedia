-- Prove2me | Theorems.hex_df.hex_3b.Thm_KKPSpectral_BN_lambdaSecond_le_lambdaMax
-- name    : KKPSpectral.BN.lambdaSecond_le_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:36.434995+00:00
-- url     : https://prove2.me/theorems/df3ba72a-5834-549b-a517-eda5c069feb1
-- title:
--   BN: lambda Second le lambda Max
-- statement:
--   The BN construction uses the lambda Second le lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L339-L341
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L339-L341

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

theorem KKPSpectral.BN.lambdaSecond_le_lambdaMax (hA : A.IsHermitian) [Nontrivial n] :
    lambdaSecond hA ≤ lambdaMax hA := by sorry

alias «BN».«lambdaSecond_le_lambdaMax» := KKPSpectral.BN.lambdaSecond_le_lambdaMax
