-- Prove2me | Theorems.hex_f9.hex_d1.Thm_GlobalTheory_FunObj_GivenAdm_exists_types
-- name    : GlobalTheory.FunObj.GivenAdm.exists_types
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:15:20.408831+00:00
-- url     : https://prove2.me/theorems/f9d117c2-7646-5f75-8873-ba615e640463
-- title:
--   Given Adm: exists types
-- statement:
--   The Given Adm construction uses the exists types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L359-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L359-L380

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}

theorem GlobalTheory.FunObj.GivenAdm.exists_types (hL : L.Is μ₀) (hw : w ∈ locPl G t) :
    ∃ P : ∀ j, TypeDatum (Kw w) (Ix (Fin D.R.r) (Fin D.R.t) j), (∀ j, (P j).J = stepGroup L t w j) ∧
      (∀ j, ∃ ν : (Kw w)ˣ →* ℂˣ, (∀ x : (Kw w)ˣ, valuation (Kw w) (x : Kw w) = 1 →
        (locGrid G t w).mu (j + 1) x = (ν x)⁻¹) ∧ HasTypes ν (P j).toLevel (P (j + 1)).toLevel (stepFn L t w j)) ∧
      (∀ g, (P 0).lam g = 1) ∧ (w ∉ G.pl.W0 → KO (Kw w) _ ≤ (P 0).J) := by sorry
