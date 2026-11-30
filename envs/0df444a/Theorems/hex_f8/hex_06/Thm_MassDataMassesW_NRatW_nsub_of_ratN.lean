-- Prove2me | Theorems.hex_f8.hex_06.Thm_MassDataMassesW_NRatW_nsub_of_ratN
-- name    : MassDataMassesW.NRatW.nsub_of_ratN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:39.483678+00:00
-- url     : https://prove2.me/theorems/f80658ce-0ab4-57b6-be01-1c3b4b470fa8
-- title:
--   NRat W: nsub of rat N
-- statement:
--   The NRat W construction uses the nsub of rat N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/NfinOfRatN.lean#L157-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/NfinOfRatN.lean#L157-L180

import Definitions.hex_84.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SumKfMulZREqZero
import Definitions.hex_4f.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NfinOfRatN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
open MassDataMassesW MassDataMassesW.NRatW
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem MassDataMassesW.NRatW.nsub_of_ratN (γ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (h : HAd X.B.I)
    (hM : ((HA.mat (AF X.B.I.F) X.B.I.cm.sig X.B.I.J h : GL (Fin X.B.I.n) (AF X.B.I.F ⊗[X.B.I.F] X.B.I.E)) :
      Matrix (Fin X.B.I.n) (Fin X.B.I.n) (AF X.B.I.F ⊗[X.B.I.F] X.B.I.E)) =
      γ.map (inclR (AF X.B.I.F)))
    (hR : RatN X.eR (Kf X X.eR) γ) :
    h ∈ Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) := by sorry
