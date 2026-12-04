-- Prove2me | Theorems.hex_e3.hex_8c.Thm_GlobalTheory_RouteSeesaw_externalProductOnHermitianSum_add_left
-- name    : GlobalTheory.RouteSeesaw.externalProductOnHermitianSum_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:38:35.849786+00:00
-- url     : https://prove2.me/theorems/e38c40c5-88d4-5824-b1a4-79c241cc6cd8
-- title:
--   Route Seesaw: external Product On Hermitian Sum add left
-- statement:
--   The Route Seesaw construction uses the external Product On Hermitian Sum add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExternalProductOnHermitianSumSmulLeft.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExternalProductOnHermitianSumSmulLeft.lean#L38-L40

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExternalProductOnHermitianSumSmulLeft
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RouteSeesaw
variable {D : D7}

theorem GlobalTheory.RouteSeesaw.externalProductOnHermitianSum_add_left {S A B : HSp D} (φ₁ φ₂ : WO S A → ℂ) (φ' : WO S B → ℂ) :
    box2 (φ₁ + φ₂) φ' = box2 φ₁ φ' + box2 φ₂ φ' := by sorry
