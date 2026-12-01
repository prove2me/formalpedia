-- Prove2me | Theorems.hex_dc.hex_ea.Thm_KKPSpectral_BN_nonempty_rayleighOnSpanPair
-- name    : KKPSpectral.BN.nonempty_rayleighOnSpanPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:19.196515+00:00
-- url     : https://prove2.me/theorems/dcead056-5c3a-5628-827d-adbec69eb67a
-- title:
--   BN: nonempty rayleigh On Span Pair
-- statement:
--   The BN construction uses the nonempty rayleigh On Span Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L232-L239
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L232-L239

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

theorem KKPSpectral.BN.nonempty_rayleighOnSpanPair {i j : n} :
    (rayleighOnSpanPair A i j).Nonempty := by sorry

alias «BN».«nonempty_rayleighOnSpanPair» := KKPSpectral.BN.nonempty_rayleighOnSpanPair
