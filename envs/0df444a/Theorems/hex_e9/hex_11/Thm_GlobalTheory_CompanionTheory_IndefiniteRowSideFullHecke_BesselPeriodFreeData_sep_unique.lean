-- Prove2me | Theorems.hex_e9.hex_11.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_BesselPeriodFreeData_sep_unique
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.sep_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:28.501154+00:00
-- url     : https://prove2.me/theorems/e9119d08-bd4c-5e55-b145-1950c3e10034
-- title:
--   Bessel Period Free Data: sep unique
-- statement:
--   The Bessel Period Free Data construction uses the sep unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L294-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L294-L303

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_UnfDefs
import Definitions.hex_78.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_BesPerSt
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_aa.hex_3c.Def_Development_AutomorphicSpectrum_ParallelStatements_FiniteSums_BesselPeriodFreeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi
  Formalism.IndefR.Mult MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
variable {D : D7}
variable {u : D.what₂.Word}
variable {R : RealData D u} (a : RealVec R → (∀ j, Ginf D j) → ℂ) (p : ∀ fd : FreeData R, (∀ j, GfC (fd.Y j)) → ℂ)

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.sep_unique {a' : RealVec R → (∀ j, Ginf D j) → ℂ} {p' : ∀ fd : FreeData R, (∀ j, GfC (fd.Y j)) → ℂ}
    (h : IsSep a p) (h' : IsSep a' p') (hQ : ∃ fd : FreeData R, fd.OK ∧ ∃ da x y, fd.Q da x y ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ da x, a' da x = c * a da x := by sorry
