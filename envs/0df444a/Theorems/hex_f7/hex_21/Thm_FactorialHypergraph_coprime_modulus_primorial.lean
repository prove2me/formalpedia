-- Prove2me | Theorems.hex_f7.hex_21.Thm_FactorialHypergraph_coprime_modulus_primorial
-- name    : FactorialHypergraph.coprime_modulus_primorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:49.844343+00:00
-- url     : https://prove2.me/theorems/f7211fcf-0a9e-59a6-812c-2a87fed40712
-- title:
--   Factorial Hypergraph: coprime modulus primorial
-- statement:
--   Every prime dividing the modulus of a rainbow edge cover exceeds `L`, so the modulus
--   is coprime to the primorial `W = ∏_{p ≤ L} p`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L44-L56
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Transference.lean#L44-L56

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}

theorem FactorialHypergraph.coprime_modulus_primorial (C : RainbowCover L) :
    Nat.Coprime C.modulus (primorial L) := by sorry
