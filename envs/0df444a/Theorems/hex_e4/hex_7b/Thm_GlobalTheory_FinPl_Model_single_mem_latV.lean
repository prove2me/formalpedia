-- Prove2me | Theorems.hex_e4.hex_7b.Thm_GlobalTheory_FinPl_Model_single_mem_latV
-- name    : GlobalTheory.FinPl.Model.single_mem_latV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:09:53.349002+00:00
-- url     : https://prove2.me/theorems/e47b62d3-11b0-5fd0-a476-6fa747a859ea
-- title:
--   Model: single mem lat V
-- statement:
--   The Model construction uses the single mem lat V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SingleMemIdAt.lean#L154-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SingleMemIdAt.lean#L154-L169

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt

theorem GlobalTheory.FinPl.Model.single_mem_latV (S : HSp D) (L : Lat S) (v : Pl D) (i : Fin S.rank)
    (hL : ∀ b : 𝓞 D.host.E, Pi.single i (b : D.host.E) ∈ L) :
    intAE D ≤ (latV S L (· = v)).comap ((AddMonoidHom.single (fun _ : Fin S.rank => AE D) i).comp
      ((singleTens D.host.E v).toAddMonoidHom.comp (GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.compFin D v).toAddMonoidHom)) := by sorry
