-- Prove2me | Theorems.hex_dd.hex_59.Thm_PI_MassDataKppVolLemmas_HelpSng_mem_Kf
-- name    : PI.MassDataKppVolLemmas.HelpSng_mem_Kf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:57.039384+00:00
-- url     : https://prove2.me/theorems/dd59ff1f-cff3-52d0-a25b-7a9881d96a2f
-- title:
--   Mass Data Kpp Vol Lemmas: Help Sng mem Kf
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Help Sng mem Kf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L215-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/HelpSng.lean#L215-L225

import Mathlib
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_14.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_HelpSng
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F))

theorem PI.MassDataKppVolLemmas.HelpSng_mem_Kf (k : HA (Fv I.F p) I.cm.sig I.J)
    (hk : k ∈ Kv I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) p) :
    sngHA I p k ∈ Kf I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) := by sorry
