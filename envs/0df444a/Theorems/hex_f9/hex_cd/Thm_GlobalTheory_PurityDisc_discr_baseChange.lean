-- Prove2me | Theorems.hex_f9.hex_cd.Thm_GlobalTheory_PurityDisc_discr_baseChange
-- name    : GlobalTheory.PurityDisc.discr_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:35.340304+00:00
-- url     : https://prove2.me/theorems/f9cd3169-e28e-5e5d-9769-fe3e26c242d9
-- title:
--   Purity Disc: discr base Change
-- statement:
--   The Purity Disc construction uses the discr base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimes.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfEtaleAtHeightOnePrimes.lean#L12-L21

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityDisc
open TensorProduct

theorem GlobalTheory.PurityDisc.discr_baseChange (R A S : Type) [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
    [Algebra R S] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) :
    Algebra.discr S (Algebra.TensorProduct.basis S b) = algebraMap R S (Algebra.discr R b) := by sorry
