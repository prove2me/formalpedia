-- Prove2me | Theorems.hex_df.hex_f9.Thm_DeciSigma1_Words_ChainBound_chainBoundFrom
-- name    : DeciSigma1.Words.ChainBound.chainBoundFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:51:45.372796+00:00
-- url     : https://prove2.me/theorems/dff9c70d-5ca0-4f00-af79-28c89f0dc8a2
-- title:
--   Chain Bound: chain Bound From
-- statement:
--   The Chain Bound construction uses the chain Bound From property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Words/SuffixChains.lean#L236-L240
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Words/SuffixChains.lean#L236-L240

module
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_bd.hex_8f.Def_LeanPool_DeciSigma1_Words_SuffixChains
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Words
open DeciSigma1.Readers
variable {α : Type}
variable [DecidableEq α]

theorem DeciSigma1.Words.ChainBound.chainBoundFrom {t : List α} {Sb : ℕ} (h : ChainBound t Sb) (b₀ : ℕ) :
    ChainBoundFrom t b₀ Sb := by sorry
