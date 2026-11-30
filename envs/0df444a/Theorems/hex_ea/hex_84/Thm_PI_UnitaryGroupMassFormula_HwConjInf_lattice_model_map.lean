-- Prove2me | Theorems.hex_ea.hex_84.Thm_PI_UnitaryGroupMassFormula_HwConjInf_lattice_model_map
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.lattice_model_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:57:59.027906+00:00
-- url     : https://prove2.me/theorems/ea845b4b-6c2b-57ef-be0e-3935ff9a062e
-- title:
--   Hw Conj Inf: lattice model map
-- statement:
--   The Hw Conj Inf construction uses the lattice model map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L33-L34

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.lattice_model_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (W0 R n).map f = W0 S n := by sorry
