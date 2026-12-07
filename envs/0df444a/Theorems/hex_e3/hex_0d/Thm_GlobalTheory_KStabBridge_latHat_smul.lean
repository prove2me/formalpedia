-- Prove2me | Theorems.hex_e3.hex_0d.Thm_GlobalTheory_KStabBridge_latHat_smul
-- name    : GlobalTheory.KStabBridge.latHat_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:14:37.268402+00:00
-- url     : https://prove2.me/theorems/e30df15d-22a1-5080-aa36-3a85f875db51
-- title:
--   KStab Bridge: lat Hat smul
-- statement:
--   The KStab Bridge construction uses the lat Hat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L88-L99

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
variable {D : D7}

theorem GlobalTheory.KStabBridge.latHat_smul {n : ℕ} (Ls : Set (Fin n → D.host.E)) {t : Af D.host.F} (ht : t ∈ intAf D.host.F)
    {y : Fin n → Af D.host.F ⊗[D.host.F] D.host.E} (hy : y ∈ latHat D.host.F D.host.E Ls) :
    (t ⊗ₜ[D.host.F] (1 : D.host.E)) • y ∈ latHat D.host.F D.host.E Ls := by sorry
