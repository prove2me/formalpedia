-- Prove2me | Theorems.hex_ef.hex_57.Thm_GlobalTheory_AutFunCounterexample_ext_unitary
-- name    : GlobalTheory.AutFunCounterexample.ext_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:06.721784+00:00
-- url     : https://prove2.me/theorems/ef575eca-17f7-44c3-a92c-8f82074a50be
-- title:
--   Aut Fun Counterexample: ext unitary
-- statement:
--   The Aut Fun Counterexample construction uses the ext unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L130-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean#L130-L157

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}

theorem GlobalTheory.AutFunCounterexample.ext_unitary {R : Type} [CommRing R] (σ : R →+* R) {n r : ℕ} (J : Matrix (Fin n) (Fin n) R)
    (G : Matrix (Fin r) (Fin r) R) (P : Matrix (Fin n) (Fin r) R) (Q : Matrix (Fin r) (Fin n) R)
    (h1 : J * P = cT σ Q * G) (h2 : cT σ P * J = G * Q) (h3 : Q * P = 1) (h : Matrix (Fin r) (Fin r) R)
    (hh : cT σ h * G * h = G) :
    cT σ (1 + P * (h - 1) * Q) * J * (1 + P * (h - 1) * Q) = J := by sorry
