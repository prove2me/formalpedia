-- Prove2me | Theorems.hex_f7.hex_28.Thm_GlobalTheory_RowTie_admissible_of_rank_one_unitary
-- name    : GlobalTheory.RowTie.admissible_of_rank_one_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:52:47.782239+00:00
-- url     : https://prove2.me/theorems/f728da07-7c82-514f-a0a4-f845b59c125a
-- title:
--   Row Tie: admissible of rank one unitary
-- statement:
--   The Row Tie construction uses the admissible of rank one unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdmissibleOfRankOneUnitary.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdmissibleOfRankOneUnitary.lean#L10-L12

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_1c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfRankOneUnitaryStatement
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleOfRankOneUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.RowTie

theorem GlobalTheory.RowTie.admissible_of_rank_one_unitary : ∀ (D : D7) (T : WDTie D.nd D.naut), RankOneUnitary T → (∀ (a : ℕ) (π : D.naut.CG a), 2 ≤ a → D.naut.csd π → D.naut.ralg π → ∀ w, D.naut.tempered (D.naut.locG π w)) → Formalism.MainNotions.SumRepresentations.adm7 D := by sorry
