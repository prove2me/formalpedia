-- Prove2me | Theorems.hex_fd.hex_3b.Thm_P2M_GlobalTheory_ClassFin_OrbitProper_tpow_one__49c03cd7776c
-- name    : P2M_GlobalTheory_ClassFin_OrbitProper_tpow_one__49c03cd7776c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:51.416677+00:00
-- url     : https://prove2.me/theorems/fd3b203e-d0ee-5d1e-b0ba-882303816c59
-- title:
--   P2 M Global Theory Class Fin Orbit Proper tpow one  49c03cd7776c: P2 M Global Theory Class Fin Orbit Proper tpow one  49c03cd7776c
-- statement:
--   The P2 M Global Theory Class Fin Orbit Proper tpow one  49c03cd7776c construction uses the P2 M Global Theory Class Fin Orbit Proper tpow one  49c03cd7776c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorSLOrbitMapProperOfIsClosed.lean#L18-L22

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorSLOrbitMapProperOfIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.OrbitProper
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_ClassFin_OrbitProper_tpow_one__49c03cd7776c (n : ℕ) : tpow n (1 : Matrix ι ι ℂ) = 1 := by sorry

alias «GlobalTheory».«ClassFin».«OrbitProper».«tpow_one'» := P2M_GlobalTheory_ClassFin_OrbitProper_tpow_one__49c03cd7776c
