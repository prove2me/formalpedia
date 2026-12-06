-- Prove2me | Theorems.hex_f6.hex_dc.Thm_GlobalTheory_LatSandwich_mem_stdLat_iff
-- name    : GlobalTheory.LatSandwich.mem_stdLat_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:05:37.545666+00:00
-- url     : https://prove2.me/theorems/f6dcdf6a-a49c-5f6b-9d0d-e9d01f9eb4ce
-- title:
--   Lat Sandwich: mem std Lat iff
-- statement:
--   The Lat Sandwich construction uses the mem std Lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNsmulMemOfSpan.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNsmulMemOfSpan.lean#L41-L46

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNsmulMemOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.LatSandwich
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LatSandwich.mem_stdLat_iff {n : ℕ} (x : Fin n → E) : x ∈ Formalism.L2.Pj.stdLat E n ↔ ∀ i, IsIntegral ℤ (x i) := by sorry
