-- Prove2me | Theorems.hex_f9.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_isUnit_det_cs
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.isUnit_det_cs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:59:42.069366+00:00
-- url     : https://prove2.me/theorems/f94fad3b-d6c8-5dc2-a3e7-f609f42aeb5f
-- title:
--   Sh Nu: is Unit det cs
-- statement:
--   The Sh Nu construction uses the is Unit det cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L76-L81

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.isUnit_det_cs (σ : E →ₐ[F] E) {a : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)} (ha : IsUnit a.det) :
    IsUnit (cs σ a).det := by sorry
