-- Prove2me | Theorems.hex_df.hex_3a.Thm_KKPSpectral_BN_lambda2_eq_lambdaSecond
-- name    : KKPSpectral.BN.lambda2_eq_lambdaSecond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:06.668158+00:00
-- url     : https://prove2.me/theorems/df3aa76d-5392-5df0-b5a4-d63cdbba8b2a
-- title:
--   BN: lambda2 eq lambda Second
-- statement:
--   The BN construction uses the lambda2 eq lambda Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L299-L301
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L299-L301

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

theorem KKPSpectral.BN.lambda2_eq_lambdaSecond [Nontrivial V] :
    lambda2 G = lambdaSecond (G.isHermitian_adjMatrix ℝ) := by sorry

alias «BN».«lambda2_eq_lambdaSecond» := KKPSpectral.BN.lambda2_eq_lambdaSecond
