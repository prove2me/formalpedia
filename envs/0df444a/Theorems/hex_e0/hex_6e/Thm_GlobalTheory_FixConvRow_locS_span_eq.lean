-- Prove2me | Theorems.hex_e0.hex_6e.Thm_GlobalTheory_FixConvRow_locS_span_eq
-- name    : GlobalTheory.FixConvRow.locS_span_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:46:17.26246+00:00
-- url     : https://prove2.me/theorems/e06e4b10-c2ce-5b3b-9faa-762aa61aaebf
-- title:
--   Fix Conv Row: loc S span eq
-- statement:
--   The Fix Conv Row construction uses the loc S span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedConvOfIntegralFlagLattice.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedConvOfIntegralFlagLattice.lean#L41-L64

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotDvdAbsNormDifferent
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGen
import Definitions.hex_86.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedConvOfIntegralFlagLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
noncomputable section
open GlobalTheory GlobalTheory.FixConvRow
open IsDedekindDomain
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.FixConvRow.locS_span_eq {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (M : Submonoid (𝓞 E)) {r : ℕ} (e : Fin r → V) (I : Fin r → Set E) (c : Fin r → E)
    (h1 : ∀ a, ∃ s ∈ M, algebraMap (𝓞 E) E s * c a ∈ I a)
    (h2 : ∀ a, ∀ x ∈ I a, ∃ s ∈ M, ∃ o : 𝓞 E, algebraMap (𝓞 E) E s * x = algebraMap (𝓞 E) E o * c a) :
    Formalism.HermitianLatticesTheory.locS M (Submodule.span (𝓞 E) {y | ∃ (a : Fin r) (x : E), x ∈ I a ∧ y = x • e a}) =
      Formalism.HermitianLatticesTheory.locS M (Submodule.span (𝓞 E) (Set.range fun a => c a • e a)) := by sorry
