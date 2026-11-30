-- Prove2me | Theorems.hex_e3.hex_be.Thm_GlobalTheory_TwSys_InertiaElt_exists_coprime_dvd_mul_pow
-- name    : GlobalTheory.TwSys.InertiaElt.exists_coprime_dvd_mul_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:32:40.93234+00:00
-- url     : https://prove2.me/theorems/e3be4be2-40e2-52ca-b5f5-79a000ccdcdc
-- title:
--   Inertia Elt: exists coprime dvd mul pow
-- statement:
--   The Inertia Elt construction uses the exists coprime dvd mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameInertiaElementAtAuxiliaryPrime.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameInertiaElementAtAuxiliaryPrime.lean#L10-L24

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameInertiaElementAtAuxiliaryPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.InertiaElt
open Filter Topology

theorem GlobalTheory.TwSys.InertiaElt.exists_coprime_dvd_mul_pow (m : ℕ) (o : ℕ) (ho : o ≠ 0) : ∃ t K : ℕ, Nat.Coprime t m ∧ o ∣ t * m ^ K := by sorry
