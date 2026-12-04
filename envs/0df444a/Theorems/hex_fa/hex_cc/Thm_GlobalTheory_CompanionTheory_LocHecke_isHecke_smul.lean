-- Prove2me | Theorems.hex_fa.hex_cc.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_smul
-- name    : GlobalTheory.CompanionTheory.LocHecke.isHecke_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:02:34.971033+00:00
-- url     : https://prove2.me/theorems/facc7257-044c-56fc-a22d-e6f57ee1b73d
-- title:
--   Loc Hecke: is Hecke smul
-- statement:
--   The Loc Hecke construction uses the is Hecke smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalAlgebraHolds.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalAlgebraHolds.lean#L120-L124

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHecke
variable {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.LocHecke.isHecke_smul {K' : Subgroup G} {f : G → ℂ} (z : ℂ) (h : IsHecke K' f) : IsHecke K' (z • f) := by sorry
