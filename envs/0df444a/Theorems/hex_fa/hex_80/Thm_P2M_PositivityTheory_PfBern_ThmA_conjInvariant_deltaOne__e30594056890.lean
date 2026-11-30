-- Prove2me | Theorems.hex_fa.hex_80.Thm_P2M_PositivityTheory_PfBern_ThmA_conjInvariant_deltaOne__e30594056890
-- name    : P2M_PositivityTheory_PfBern_ThmA_conjInvariant_deltaOne__e30594056890
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:21.118055+00:00
-- url     : https://prove2.me/theorems/fa8039ac-92a9-58d5-a763-4cd62b8d684a
-- title:
--   P2 M Positivity Theory Pf Bern Thm A conj Invariant delta One  e30594056890: P2 M Positivity Theory Pf Bern Thm A conj Invariant delta One  e30594056890
-- statement:
--   The P2 M Positivity Theory Pf Bern Thm A conj Invariant delta One  e30594056890 construction uses the P2 M Positivity Theory Pf Bern Thm A conj Invariant delta One  e30594056890 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/ConjugationInvariantDistributions/TheoremA.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/ConjugationInvariantDistributions/TheoremA.lean#L49-L53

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

theorem P2M_PositivityTheory_PfBern_ThmA_conjInvariant_deltaOne__e30594056890 (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) :
    ConjInvariant (Mir k n) (deltaOne (G := GL (Fin (n + 1)) k)) ∧
      ConjInvariant ⊤ (deltaOne (G := GL (Fin (n + 1)) k)) := by sorry

alias «PositivityTheory».«PfBern».«ThmA».«conjInvariant_deltaOne'» := P2M_PositivityTheory_PfBern_ThmA_conjInvariant_deltaOne__e30594056890
