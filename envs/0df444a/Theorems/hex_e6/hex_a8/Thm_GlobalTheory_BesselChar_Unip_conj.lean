-- Prove2me | Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
-- name    : GlobalTheory.BesselChar.Unip.conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:03:03.455724+00:00
-- url     : https://prove2.me/theorems/e6a8aa24-f670-5b43-94e8-efd1b0e850d3
-- title:
--   Unip: conj
-- statement:
--   The Unip construction uses the conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean#L107-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BesselCharacterGenericCharacterLaws.lean#L107-L113

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}

theorem GlobalTheory.BesselChar.Unip.conj {E : Matrix (Fin n) (Fin ρ) R} {K : Matrix (Fin ρ) (Fin n) R} {M G G' : Matrix (Fin n) (Fin n) R}
    (h : Unip E K M) (hG : G * E = E) (hG' : G' * E = E) (hGG : G * G' = 1) (hK : K * G' = K) :
    Unip E K (G * M * G') := by sorry
