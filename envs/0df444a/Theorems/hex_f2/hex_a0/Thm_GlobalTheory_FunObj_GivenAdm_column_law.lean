-- Prove2me | Theorems.hex_f2.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_column_law
-- name    : GlobalTheory.FunObj.GivenAdm.column_law
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:24:43.995837+00:00
-- url     : https://prove2.me/theorems/f2a06695-fa1d-5d66-9c22-228c27bd3e3f
-- title:
--   Given Adm: column law
-- statement:
--   The Given Adm construction uses the column law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L480-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L480-L514

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one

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
variable (B : Frames G) (Φ : G.Datum)

theorem GlobalTheory.FunObj.GivenAdm.column_law (hL : L.Is μ₀) (hw : w ∈ locPl G t) (g : (locGrid G t w).VertexGroup)
    (hg : ∀ Y, g Y ∈ givenLevel G t w Y) (hm : g (0, D.R.m) = 1) :
    ∃ c : ℕ → ℂˣ, c 0 = 1 ∧ c D.R.m = 1 ∧ ∀ j < D.R.m, ∀ x : (locGrid G t w).Args,
      (locGrid G t w).edgeFactor .one g (.theta 0 j) *
          givenDatum t w B Φ (.theta 0 j) ((locGrid G t w).moveArgs .one g x _) =
        (c j / c (j + 1) : ℂˣ) * givenDatum t w B Φ (.theta 0 j) (x _) := by sorry
