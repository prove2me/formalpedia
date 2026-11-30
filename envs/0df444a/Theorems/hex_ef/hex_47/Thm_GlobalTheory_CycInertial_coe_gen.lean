-- Prove2me | Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
-- name    : GlobalTheory.CycInertial.coe_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:08:37.493943+00:00
-- url     : https://prove2.me/theorems/ef47ec2b-5328-4cd9-8ce0-6d27853c3e15
-- title:
--   Cyc Inertial: coe gen
-- statement:
--   The Cyc Inertial construction uses the coe gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicPrimePowAutomorphismInertialAtPrime.lean#L34-L34

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem GlobalTheory.CycInertial.coe_gen (z : K) : (gen z : K) = z := by sorry

attribute [defeq] GlobalTheory.CycInertial.coe_gen
