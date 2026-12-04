-- Prove2me | Theorems.hex_f9.hex_0c.Thm_GlobalTheory_LevelsProd_rx_apply
-- name    : GlobalTheory.LevelsProd.rx_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:36:28.0895+00:00
-- url     : https://prove2.me/theorems/f90c66a7-18a8-5c84-a572-78e1044ce34d
-- title:
--   Levels Prod: rx apply
-- statement:
--   The Levels Prod construction uses the rx apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelsReadOnProductPrimeFieldGL.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelsReadOnProductPrimeFieldGL.lean#L23-L24

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_ca.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelsProd
variable {κ κ' : Type} [CommRing κ] [CommRing κ'] {r : ℕ}

theorem GlobalTheory.LevelsProd.rx_apply (π : Equiv.Perm (Fin r)) (u : GL (Fin r) κ) (a c : Fin r) :
    (rx κ π u).val a c = u.val (π a) (π c) := by sorry
