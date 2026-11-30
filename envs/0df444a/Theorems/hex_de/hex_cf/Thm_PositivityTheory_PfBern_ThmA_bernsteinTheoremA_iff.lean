-- Prove2me | Theorems.hex_de.hex_cf.Thm_PositivityTheory_PfBern_ThmA_bernsteinTheoremA_iff
-- name    : PositivityTheory.PfBern.ThmA.bernsteinTheoremA_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:29:52.39814+00:00
-- url     : https://prove2.me/theorems/decf07b0-cbd4-5585-a0a8-43ea4f4db412
-- title:
--   Thm A: bernstein Theorem A iff
-- statement:
--   The Thm A construction uses the bernstein Theorem A iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/ConjugationInvariantDistributions/TheoremA.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/ConjugationInvariantDistributions/TheoremA.lean#L42-L47

import Mathlib
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_37.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_ConjugationInvariantDistributions_TheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.BZMir
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem PositivityTheory.PfBern.ThmA.bernsteinTheoremA_iff : BernsteinTheoremA ↔ BernsteinTheoremA' := by sorry
