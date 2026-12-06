-- Prove2me | Theorems.hex_f2.hex_6d.Thm_GlobalTheory_T_standardThetaPair_second_isSchwartzBruhat_conjHalf
-- name    : GlobalTheory.T.standardThetaPair_second_isSchwartzBruhat_conjHalf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:16:15.874254+00:00
-- url     : https://prove2.me/theorems/f26d32cd-d76f-585c-8214-4b9d1252fb21
-- title:
--   T: standard Theta Pair second is Schwartz Bruhat conj Half
-- statement:
--   The T construction uses the standard Theta Pair second is Schwartz Bruhat conj Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardThetaPairSecondIsSchwartzBruhatConjHalf.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardThetaPairSecondIsSchwartzBruhatConjHalf.lean#L184-L190

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_a0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairSecondIsSchwartzBruhatConjHalf
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.T.standardThetaPair_second_isSchwartzBruhat_conjHalf : ∀ {D : D7} (ν : (AE D)ˣ →* Circle), Continuous ν → ∀ (e : AE D) (S : Finset (Formalism.L2.DIV.Pl D.host.E)),
    IsIdemSum e S → ∀ (I : Ideal (𝓞 D.host.E)), I ≠ ⊥ → ∀ (a : ℕ) (A' WW : HSp D)
    (ΛA : Submodule (𝓞 D.host.E) (Fin A'.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin WW.rank → D.host.E)),
    IsSelfDualC A' ΛA → IsSelfDualC WW ΛW → ∀ (βA : GL (Fin A'.rank) (EAf D)) (βW : GL (Fin WW.rank) (EAf D)),
    IsSBHalf (cA D e) (latO A' WW (ΛA : Set (Fin A'.rank → D.host.E)) (ΛW : Set (Fin WW.rank → D.host.E)) fun _ => True)
      (GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.stdSnd ν e I a A' WW βA βW) := by sorry
