-- Prove2me | Theorems.hex_e8.hex_22.Thm_GlobalTheory_HenselSU_herm_self
-- name    : GlobalTheory.HenselSU.herm_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:23.686348+00:00
-- url     : https://prove2.me/theorems/e8221758-959d-59e4-881f-5c18c6d4eda5
-- title:
--   Hensel SU: herm self
-- statement:
--   The Hensel SU construction uses the herm self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L34-L37

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HenselSU.herm_self (c : R →+* R) (hc : ∀ x, c (c x) = x) (A : Matrix n n R) :
    ((((A.map c)ᵀ * A - 1).map c))ᵀ = (A.map c)ᵀ * A - 1 := by sorry
