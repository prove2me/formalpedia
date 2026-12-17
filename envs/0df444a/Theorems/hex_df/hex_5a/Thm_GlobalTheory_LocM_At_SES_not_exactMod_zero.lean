-- Prove2me | Theorems.hex_df.hex_5a.Thm_GlobalTheory_LocM_At_SES_not_exactMod_zero
-- name    : GlobalTheory.LocM.At.SES.not_exactMod_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:35:09.352955+00:00
-- url     : https://prove2.me/theorems/df5af215-089f-56a0-82b2-7c0c83973bb4
-- title:
--   SES: not exact Mod zero
-- statement:
--   The SES construction uses the not exact Mod zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsFiniteQCHomModOfExact.lean#L477-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsFiniteQCHomModOfExact.lean#L477-L479

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomAppHomOfRestrictImage
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsFiniteQCHomModOfExact
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB GlobalTheory.PtNorm
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p) {Z : ct.Mdl}
variable {ct}

theorem GlobalTheory.LocM.At.SES.not_exactMod_zero {F₁ F₂ F₃ : ct.Sh Z} (h : ct.IsInv F₂) (y : ct.Pt Z) {k : ℕ} (hk : k ≠ 0) :
    ¬ (⟨F₁, F₂, F₃, k, 0, 0⟩ : ct.SES Z).ExactMod k := by sorry
